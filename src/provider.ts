import { Worker } from 'node:worker_threads'
import { protocol, type Request, type Compilation } from './protocol/request.js'
import type { RuleSet } from './protocol/rules.js'

// One compiler lifetime per request. Wait for exit before planning a proof,
// including when the compiler sends a result and then fails during shutdown.
function run<T>(
  workerData: Request | { schema: typeof protocol; manifest: string; text: string },
): Promise<T> {
  return new Promise((resolve, reject) => {
    const worker = new Worker(new URL(import.meta.resolve('@ts2lean/compiler/worker')), {
      workerData,
      execArgv: [],
    })
    let reply: T | undefined
    worker.once('message', (data: T) => {
      reply = data
    })
    worker.once('error', reject)
    worker.once('messageerror', reject)
    worker.once('exit', (code) => {
      if (code !== 0 || reply === undefined) reject(Error('Compiler exited without a result (' + code + ')'))
      else resolve(reply)
    })
  })
}

export function compileProject(request: Request) {
  return run<Compilation>(request)
}
export function parseManifest(manifest: string, text: string) {
  return run<RuleSet>({ schema: protocol, manifest, text })
}
