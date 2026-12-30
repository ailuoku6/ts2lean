import { execFile } from 'node:child_process'
import { promisify } from 'node:util'
import { readFile, writeFile, rename } from 'node:fs/promises'
import { join } from 'node:path'
import { auditOutput } from './extension.js'
import type { Report } from './public-types.js'
import type { Certified } from './proof/output.js'
import { typeOf } from './proof/layout.js'
import { sha256 } from './core/digest.js'

// Import only the modules just checked by this run. Never load an .olean path
// from annotations, an old manifest or the application directory.
export async function compose(
  report: Report,
  entries: { id: number; ir: Certified }[],
  lean: string,
  timeout: number,
) {
  const dir = report.artifacts
  const file = join(dir, 'Combined.lean'),
    module = join(dir, 'Combined.olean'),
    log = join(dir, 'Combined.log')
  const imports: string[] = [],
    types: string[] = [],
    proofs: string[] = []
  const inputs = new Map<string, string>()
  for (const { id, ir } of entries) {
    const p = report.proofs[id],
      cert = p.certificate!
    if (
      !cert.kernelChecked ||
      p.leanModule !== join(dir, 'F' + id + '.olean') ||
      sha256(await readFile(p.leanFile!, 'utf8')) !== cert.leanSha256
    )
      throw Error('Missing or stale Lean input')
    for (const f of cert.functions) {
      const before = inputs.get(f.source.file)
      if (before !== undefined && before !== f.sha256) throw Error('Conflicting source snapshots')
      inputs.set(f.source.file, f.sha256)
    }
    imports.push('import F' + id)
    const root = ir.program.at(-1)!,
      prefix = 'ts2lean.F' + id + '.',
      f = prefix + root.id
    const bind = root.args.map((s, i) => '(x' + i + ' : ' + typeOf(s) + ')').join(' ')
    const args = root.args.map((_, i) => ' x' + i).join('')
    if (root.policy) {
      types.push(
        '(' +
          (bind ? '∀ ' + bind + ', ' : '') +
          prefix +
          'RuleCert.Checked (' +
          f +
          '_pre_src' +
          args +
          ') (' +
          f +
          '_src' +
          args +
          ') (' +
          f +
          '_policy' +
          args +
          '))',
      )
      proofs.push(f + '_checked')
      if (root.seed) {
        types.push(f + '_history')
        proofs.push(f + '_history_ok')
      }
    }
    root.posts.forEach((_, i) => {
      types.push(
        '(' +
          (bind ? '∀ ' + bind + ', ' : '') +
          prefix +
          'TsCert.Satisfies (' +
          f +
          '_pre_src' +
          args +
          ') (' +
          f +
          '_src' +
          args +
          ') (' +
          f +
          '_post' +
          i +
          '_src' +
          args +
          '))',
      )
      proofs.push(f + '_correct' + i)
    })
  }
  if (!types.length) throw Error('No verified contracts to compose')
  for (const [path, hash] of inputs)
    if (sha256((await readFile(path, 'utf8')).replace(/^\uFEFF/, '')) !== hash)
      throw Error('Source changed during verification: ' + path)
  const theorem = 'ts2lean.allContracts'
  const source =
    imports.join('\n') +
    '\nset_option maxRecDepth 8192\ntheorem ' +
    theorem +
    ' :\n  ' +
    types.join(' ∧\n  ') +
    ' :=\n  ' +
    (proofs.length === 1 ? proofs[0] : '⟨' + proofs.join(', ') + '⟩') +
    '\n#print axioms ' +
    theorem +
    '\n'
  await writeFile(file, source)
  try {
    const { stdout, stderr } = await promisify(execFile)(
      lean,
      ['-DwarningAsError=true', '--root=' + dir, '-o', module + '.pending', file],
      {
        timeout,
        cwd: dir,
        env: { ...process.env, LEAN_PATH: dir },
      },
    )
    await writeFile(log, stdout + stderr)
    const issue = auditOutput(stdout + stderr, [theorem])
    if (issue) throw Error(issue.message)
    await rename(module + '.pending', module)
    return { theorem, claims: proofs, leanFile: file, leanModule: module, leanSha256: sha256(source), log }
  } catch (err) {
    const e = err as { stdout?: string; stderr?: string; message: string }
    await writeFile(log, [e.stdout, e.stderr, e.message].join('\n'))
    throw Error('Composition failed. See ' + log)
  }
}
