import { test } from 'node:test'
import { registerHooks } from 'node:module'
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import type { Compilation, Request } from '../dist/protocol/request.js'

const root = join(import.meta.dirname, '..')
const cli = join(root, 'compiler/dist/compiler/cli.js')
const dir = mkdtempSync(join(tmpdir(), 'ts2lean-boundary-'))
const project = join(dir, 'tsconfig.json')
writeFileSync(
  project,
  JSON.stringify({ compilerOptions: { strict: true, types: [], target: 'ES2022' }, files: ['main.ts'] }),
)
const main = join(dir, 'main.ts')
const request: Request = {
  schema: 'ts2lean.compiler/1',
  options: { project, command: 'check' },
  kinds: ['business'],
  sets: [],
}

test('the verifier never imports a source compiler and the compiler never imports a prover', () => {
  const src = join(root, 'src')
  const all = readdirSync(src, { recursive: true, encoding: 'utf8' })
  assert.ok(!all.includes('lowering'))
  for (const f of all.filter((name) => name.endsWith('.ts'))) {
    const code = readFileSync(join(src, f), 'utf8')
    assert.doesNotMatch(
      code,
      /(?:from\s*|import\s*\(?\s*)['"](?:typescript|@scriptc\/compiler|[^'"]*\/compiler\/)/,
      f,
    )
    assert.doesNotMatch(code, /\bts\.(?:is[A-Z]|SyntaxKind)|\blowerProgram\b/, f)
  }
  const compiler = join(root, 'compiler')
  for (const name of readdirSync(compiler).filter((f) => f.endsWith('.ts'))) {
    const code = readFileSync(join(compiler, name), 'utf8')
    for (const [, specifier] of code.matchAll(/(?:from\s*|import\s*\(?\s*)['"]([^'"]+)['"]/g))
      if (specifier.startsWith('..')) assert.match(specifier, /^\.\.\/src\/protocol\//, name)
  }
})

test('standalone compiler and Core verification round-trip with no source, compiler or saved status', async () => {
  writeFileSync(
    main,
    `/** @prove r=>r===x+1n */
export function before(x:bigint){return x}
/** @prove r=>r===x+1n */
export function after(x:bigint){return x+1n}`,
  )
  const batch: Compilation = JSON.parse(
    execFileSync(process.execPath, [cli], { input: JSON.stringify(request), encoding: 'utf8' }),
  )
  assert.equal(batch.schema, request.schema)
  assert.deepEqual(batch.diagnostics, [])
  assert.equal(batch.outputs.length, 2)
  writeFileSync(main, 'no longer valid TypeScript')
  const hooks = registerHooks({
    resolve(specifier, ctx, next) {
      assert.doesNotMatch(specifier, /^(typescript|@scriptc|node:worker_threads)/)
      const result = next(specifier, ctx)
      assert.doesNotMatch(
        result.url,
        /\/(compiler|node_modules\/typescript|node_modules\/@scriptc)\/|\/(provider|project)\.js$/,
      )
      return result
    },
  })
  try {
    const { verifyCore } = await import('../dist/core-api.js')
    for (const [i, output] of batch.outputs.entries()) {
      assert.ok('unit' in output)
      assert.equal(output.unit.configDigest, batch.inputDigest)
      assert.ok(!('status' in output.target) && !('checked' in output.unit))
      const result = await verifyCore(output.unit, { out: dir })
      assert.equal(result.status, i ? 'verified' : 'counterexample')
      const file = join(result.artifacts, 'F0.core.json')
      const saved = JSON.parse(readFileSync(file, 'utf8'))
      assert.equal(saved.checked.coreDigest, result.coreDigest)
      assert.ok(result.theorems?.length)
      if (i === 0) {
        saved.checked.unit.functions[0].binding = 999
        await assert.rejects(verifyCore(saved.checked.unit, { out: dir }), { code: 'INTERNAL_IR' })
      } else {
        const repeated = await verifyCore(saved.checked.unit, { out: dir })
        assert.equal(repeated.status, 'verified')
        assert.equal(repeated.coreDigest, result.coreDigest)
      }
    }
  } finally {
    hooks.deregister()
  }
})

test('compiler protocol version mismatches fail closed', () => {
  assert.throws(
    () =>
      execFileSync(process.execPath, [cli], {
        input: JSON.stringify({ ...request, schema: 'ts2lean.compiler/0' }),
        stdio: 'pipe',
      }),
    /Unsupported compiler request/,
  )
})
