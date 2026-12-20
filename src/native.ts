import { spawnSync } from 'node:child_process'
import { dirname, join } from 'node:path'
import { existsSync, readFileSync } from 'node:fs'
import { render } from './render.js'

// scriptc compiles this entry with Node islands disabled on every target.
// TS7's compiler API executes in a separate Node process on every platform.
const args = process.argv.slice(2)
if (args.length === 1 && args[0] === '--internal-render') {
  process.stdout.write(render(JSON.parse(readFileSync(0, 'utf8'))))
} else if (args.length === 1 && (args[0] === '--version' || args[0] === '-v')) {
  const packageJson = join(dirname(process.execPath), '..', '..', 'package.json')
  console.log((JSON.parse(readFileSync(packageJson, 'utf8')) as { version: string }).version)
} else {
  const root = join(dirname(process.execPath), '..', '..')
  const worker = join(root, 'dist', 'cli.js')
  if (!existsSync(worker)) {
    console.error('ts2lean requires its package directory. Missing ' + worker)
    process.exit(2)
  }
  const node = process.env.TS2LEAN_NODE || 'node'
  const result = spawnSync(node, [worker, ...args], { stdio: 'inherit' })
  if (result.error) {
    console.error('ts2lean requires Node.js >=24. Set TS2LEAN_NODE to its executable.')
    console.error(result.error.message)
    process.exit(3)
  }
  process.exit(result.status ?? 1)
}
