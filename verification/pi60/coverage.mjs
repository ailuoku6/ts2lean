import { join } from 'node:path'
import { withProject, Failure } from '../../compiler/dist/compiler/project.js'
import { compileBodies } from '../../compiler/dist/compiler/scriptc.js'
await withProject(
  { project: join(import.meta.dirname, 'tsconfig.json') },
  async ({ targets, certified, checker, compilerOptions, diagnostics }) => {
    const bodies = await compileBodies(targets, certified, checker, compilerOptions)
    const whole = [],
      other = []
    for (const t of targets) {
      const region = bodies.get(t.fn.body)
      if (region && !(region instanceof Failure) && !region.inputs) whole.push(t.name)
      else
        other.push({ name: t.name, reason: region instanceof Failure ? region.message : 'model or fragment' })
    }
    console.log(JSON.stringify({ whole, other, diagnostics }))
  },
)
