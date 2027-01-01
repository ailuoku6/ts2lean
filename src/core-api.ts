import { mkdir, mkdtemp, writeFile } from 'node:fs/promises'
import { join, resolve } from 'node:path'
import { inspectLean, prove } from './lean.js'
import { resolveLeanToolchain } from './lean-bootstrap.js'
import { prepare } from './prepare.js'
import type { CoreUnit } from './core/cfg.js'
import type { StructuredProgram } from './protocol/program.js'
import type { Kind } from './protocol/request.js'

export type { StructuredProgram, CoreUnit }
export interface CoreOptions {
  kind?: Kind
  certificate?: boolean
  maxLive?: number
  unroll?: number
  domain?: [number, number]
  lean?: string
  timeout?: number
  out?: string
}

/** Check the supplied Core only. No source correspondence is asserted.
 * Never accept a saved plan, proof status, tactic, receipt or checked token. */
export async function verifyCore(unit: StructuredProgram | CoreUnit, options: CoreOptions = {}) {
  const { kind = 'business', certificate = false, maxLive, unroll, timeout = 120000 } = options
  if (!['business', 'nullSafety', 'resourceLifecycle', 'heapReachability', 'capacity'].includes(kind))
    throw Error('Unknown verification kind')
  if (kind === 'capacity' ? !Number.isSafeInteger(maxLive) || maxLive! < 0 : maxLive !== undefined)
    throw Error('Select capacity with a nonnegative maxLive')
  if (!Number.isSafeInteger(timeout) || timeout < 1 || timeout > 600000)
    throw Error('Timeout must be 1..600000 ms')
  if (unroll !== undefined && (!Number.isSafeInteger(unroll) || unroll < 0 || unroll > 32))
    throw Error('Unroll must be 0..32')
  const domain = options.domain?.slice() as [number, number] | undefined
  if (certificate && (kind !== 'business' || domain || unroll !== undefined))
    throw Error('Translation requires an unbounded business contract')
  const { ir, proofPlan, strategy } = prepare(
    unit,
    kind,
    { command: certificate ? 'certify' : 'check', maxLive, unroll },
    undefined,
    { domain },
  )
  const parent = resolve(options.out ?? '.ts2lean/runs')
  const lean = options.lean ?? process.env.TS2LEAN_LEAN ?? (await resolveLeanToolchain())
  const tool = await inspectLean(lean)
  if (!tool.ok) throw Error(tool.message)
  await mkdir(parent, { recursive: true })
  const dir = await mkdtemp(join(parent, 'run-'))
  await writeFile(join(dir, 'F0.core.json'), JSON.stringify(proofPlan, null, 2) + '\n')
  const result = await prove(ir, 0, { dir, lean, timeout, plan: proofPlan, interval: domain })
  return {
    ...result,
    coreDigest: proofPlan.checked.coreDigest,
    strategy,
    artifacts: dir,
    scope: proofPlan.scope,
  }
}
