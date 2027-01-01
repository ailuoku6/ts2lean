// Check compiler selection independently of the Lean verdicts.
import assert from 'node:assert/strict'
import { join } from 'node:path'
import { Failure, withProject } from '../../compiler/dist/compiler/project.js'
import { compileBodies } from '../../compiler/dist/compiler/scriptc.js'

await withProject({ project: join(import.meta.dirname, 'tsconfig.json') }, async (project) => {
  const { targets, certified, checker, compilerOptions, diagnostics } = project
  assert.deepEqual(diagnostics, [])
  assert.equal(targets.length, 80)
  const regions = await compileBodies(targets, certified, checker, compilerOptions)
  for (const target of targets) {
    const region = regions.get(target.fn.body)
    if (region instanceof Failure) throw region
    assert.ok(region && !region.inputs, target.name)
  }
  console.log(`cases.ts  ${targets.length} whole function bodies compiled through scriptc Typed IR`)
})
