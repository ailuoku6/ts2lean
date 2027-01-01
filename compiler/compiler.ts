import type { ir } from '@scriptc/compiler'
import { mkdtemp, readFile, rm, writeFile } from 'node:fs/promises'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import type { Span } from '../src/protocol/program.js'
import type { ScalarBody } from './scriptc-ir.js'

export interface Region {
  params: { name: string; type: string }[]
  source: string
  expression?: boolean
  site: (from: number, to: number) => Span
}
type Result = ScalarBody | Error
const problem = (name: string, message: string) => Object.assign(new Error(message), { name })

interface Root {
  name: string
  start: number
  end: number
  offset: number
}

// scriptc keeps process-wide compilation services. Serialize their lifetime
// across concurrent verify() calls, without serializing Lean checks.
let tail = Promise.resolve()
async function compileBatch(nodes: Region[], out: Result[]) {
  const { compile, deserializeModule, validateModule, IR_VERSION } = await import('@scriptc/compiler')
  const dir = await mkdtemp(join(tmpdir(), 'ts2lean-scriptc-'))
  try {
    const file = join(dir, 'roots.ts'),
      outPath = join(dir, 'roots.ir.json')
    let source = ''
    const roots: Root[] = []
    for (const { params, expression, source: body } of nodes) {
      const name = '__ts2lean_root_' + roots.length
      const start = source.length
      source += 'function ' + name + '(' + params.map((p) => p.name + ':' + p.type).join(',') + ') '
      if (expression) source += '{ return ('
      const offset = source.length
      source += body
      if (expression) source += '\n) }'
      roots.push({ name, start, end: source.length, offset })
      source += '\n'
    }
    // The program is only compiled. Referencing the functions as values
    // prevents reachability pruning without specializing on fake arguments.
    source += 'console.log(' + roots.map((r) => r.name).join(',') + ')\n'
    await writeFile(
      join(dir, 'tsconfig.json'),
      JSON.stringify({
        compilerOptions: {
          target: 'ES2022',
          module: 'NodeNext',
          strict: true,
          types: [],
          skipLibCheck: true,
        },
        files: ['roots.ts'],
      }),
    )
    await writeFile(file, source)
    const result = await compile(file, { outPath, outDir: dir, outputKind: 'ir' })
    if (!result.ok) {
      // Isolate a rejected sibling using the same compiler and same IR path.
      if (nodes.length > 1) {
        const half = Math.floor(nodes.length / 2)
        await compileBatch(nodes.slice(0, half), out)
        await compileBatch(nodes.slice(half), out)
        return
      }
      const d = result.diagnostics[0]
      out.push(problem('UNSUPPORTED_EXPRESSION', 'scriptc ' + d?.code + ' ' + d?.message))
      return
    }
    const module = deserializeModule(await readFile(outPath, 'utf8'))
    if (IR_VERSION !== 17 || module.irVersion !== IR_VERSION || validateModule(module).length)
      throw Error('Invalid scriptc Typed IR')
    for (const [index, { name, start, end, offset }] of roots.entries()) {
      const { site, params } = nodes[index]
      const matches = module.functions.filter((f) => f.name === name)
      const fn = matches[0]
      if (
        matches.length !== 1 ||
        fn.loc.start !== start ||
        fn.loc.end !== end ||
        fn.loc.file.replaceAll('\\', '/') !== file.replaceAll('\\', '/') ||
        fn.params.length !== params.length ||
        fn.params.some((p, i) => p.name !== params[i].name)
      )
        throw Error('Mismatched scriptc root ' + name)
      out.push({
        fn,
        unions: module.unions,
        records: module.records,
        site(loc: ir.SrcLoc) {
          if (loc.file !== fn.loc.file || loc.start < start || loc.end > end || loc.end < loc.start)
            throw problem('INTERNAL_IR', 'Invalid scriptc source span')
          return site(loc.start - offset, loc.end - offset)
        },
      })
    }
  } finally {
    await rm(dir, { recursive: true, force: true })
  }
}

export async function compileRegions(nodes: Region[]): Promise<Result[]> {
  const out: Result[] = []
  if (!nodes.length) return out
  const run = tail.then(async () => {
    for (let i = 0; i < nodes.length; i += 64) {
      const batch = nodes.slice(i, i + 64)
      try {
        await compileBatch(batch, out)
      } catch (e) {
        out.length = i
        for (const _ of batch)
          out.push(problem('INTERNAL_IR', 'scriptc: ' + (e instanceof Error ? e.message : String(e))))
      }
    }
  })
  tail = run.catch(() => {})
  await run
  return out
}
