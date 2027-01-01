#!/usr/bin/env node
import { parentPort, workerData } from 'node:worker_threads'
import { compile, parseRules } from './index.js'
import { protocol } from '../src/protocol/request.js'

if (parentPort) {
  if (workerData.schema !== protocol) throw Error('Unsupported compiler request')
  parentPort.postMessage(
    'manifest' in workerData ? parseRules(workerData.manifest, workerData.text) : await compile(workerData),
  )
} else {
  // A standalone invocation has no dependency on ts2lean or Lean.
  process.stdin.setEncoding('utf8')
  let text = ''
  for await (const chunk of process.stdin) text += chunk
  const result = await compile(JSON.parse(text))
  process.stdout.write(JSON.stringify(result) + '\n')
}
