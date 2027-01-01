// The process running search is not the process checking a proof. Only
// validated data (numbers, indices and closed terms) reach the theorem printer.
import { spawn } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { render } from '../render.js'
import type { Recurrence, Model } from '../core/formula.js'
import { formulas, type FormulaBundle } from './plan.js'
import { InvalidCore } from '../core/validate.js'

const schema = 'ts2lean.solve/1'
const program = fileURLToPath(new URL('../../formal/Solver.lean', import.meta.url))
const maxBytes = 16 * 1024 * 1024
export type Hint = [number, number, number, [string, string, string, string]]
export type Proposal = {
  kind: 'prove' | 'empty' | 'refute'
  row: string[] | null
  index: number | null
  leak: number | null
  hints: Hint[]
  probes: number
}

const decimal = (x: unknown, limit = 64000): x is string =>
  typeof x === 'string' && x.length <= limit && /^-?(0|[1-9][0-9]*)$/.test(x)
const index = (i: number, n: number) => Number.isSafeInteger(i) && i >= 0 && i < n

export function validateProposal(value: unknown, width: number, count: number): Proposal {
  const p = value as Proposal
  if (
    !p ||
    !['prove', 'refute', 'empty'].includes(p.kind) ||
    !index(p.probes, 4097) ||
    (p.leak !== null && (p.kind !== 'refute' || !index(p.leak, 4096))) ||
    (p.kind === 'refute' ? !index(p.index!, count) : p.index !== null) ||
    (p.kind === 'empty'
      ? p.row !== null
      : !Array.isArray(p.row) || p.row.length !== width || !p.row.every((x) => decimal(x))) ||
    !Array.isArray(p.hints) ||
    p.hints.length > count * 16 ||
    (p.kind === 'refute' && p.hints.length)
  )
    throw new InvalidCore('Invalid Lean solver proposal')
  const sizes = new Map<number, number>()
  for (const hint of p.hints) {
    if (!Array.isArray(hint) || hint.length !== 4) throw new InvalidCore('Invalid Lean product hint')
    const [i, x, y, bounds] = hint
    const size = (sizes.get(i) ?? 0) + 1
    if (
      !index(i, count) ||
      !index(x, width) ||
      !index(y, width) ||
      size > 16 ||
      !Array.isArray(bounds) ||
      bounds.length !== 4 ||
      !bounds.every((v) => decimal(v, 64))
    )
      throw new InvalidCore('Invalid Lean product bounds')
    sizes.set(i, size)
  }
  return { kind: p.kind, leak: p.leak, row: p.row, index: p.index, probes: p.probes, hints: p.hints }
}

export class SolverError extends Error {
  constructor(
    readonly code: string,
    message: string,
  ) {
    super(message)
  }
}

// One in-flight request per executable. Keep the interpreter warm between
// targets. Idle pipes must not keep the CLI or a library consumer alive.
function start(lean: string) {
  const child = spawn(lean, ['-DwarningAsError=true', '--run', program], { windowsHide: true })
  let idle: NodeJS.Timeout | undefined
  let failure: SolverError | undefined
  let waiting:
    | { id: number; resolve: (value: unknown) => void; reject: (e: Error) => void; timer: NodeJS.Timeout }
    | undefined
  let output = '',
    stderr = ''
  function refs(active: boolean) {
    for (const pipe of [child, child.stdin, child.stdout, child.stderr]) {
      const handle = pipe as { ref?: () => void; unref?: () => void }
      if (active) handle.ref?.()
      else handle.unref?.()
    }
  }
  function stop(message: string, code = 'LEAN_SOLVER_FAILED') {
    if (failure) return
    failure = new SolverError(code, message)
    servers.delete(lean)
    clearTimeout(idle)
    if (waiting) {
      clearTimeout(waiting.timer)
      waiting.reject(failure)
      waiting = undefined
    }
    if (child.exitCode === null) child.kill('SIGKILL')
    refs(false)
  }
  child.on('error', (e) => stop(e.message, 'LEAN_UNAVAILABLE'))
  child.on('close', (code) => stop('Lean solver exited (' + code + '). ' + (stderr + output).slice(-2000)))
  for (const stream of [child.stdin, child.stdout, child.stderr]) stream.on('error', (e) => stop(e.message))
  child.stderr.setEncoding('utf8').on('data', (chunk) => {
    stderr = (stderr + chunk).slice(-4000)
  })
  child.stdout.setEncoding('utf8').on('data', (chunk) => {
    output += chunk
    if (!waiting || output.length > maxBytes) return stop('Unexpected or oversized Lean solver response')
    if (!output.includes('\n')) return
    try {
      const answer = JSON.parse(output)
      if (typeof answer?.error === 'string') return stop(answer.error)
      if (answer?.id !== waiting.id || answer.schema !== schema || !answer.result)
        return stop('Mismatched Lean solver response')
      output = ''
      clearTimeout(waiting.timer)
      waiting.resolve(answer.result)
      waiting = undefined
      refs(false)
      idle = setTimeout(() => stop('Idle solver'), 30000).unref()
    } catch {
      stop('Malformed Lean solver response. ' + output.slice(0, 1000))
    }
  })
  return {
    get stopped() {
      return !!failure
    },
    send(id: number, line: string, timeout: number) {
      clearTimeout(idle)
      refs(true)
      return new Promise<unknown>((resolve, reject) => {
        const timer = setTimeout(() => stop('Lean solver timed out', 'LEAN_TIMEOUT'), timeout)
        waiting = { id, resolve, reject, timer }
        child.stdin.write(line + '\n')
      })
    },
  }
}

const servers = new Map<string, ReturnType<typeof start>>()
const queues = new Map<string, Promise<void>>()
let serial = 0
async function request(lean: string, timeout: number, data: object) {
  const deadline = Date.now() + timeout
  const id = ++serial
  const line = JSON.stringify({ ...data, schema, id })
  if (Buffer.byteLength(line) > maxBytes)
    throw new SolverError('LEAN_SOLVER_FAILED', 'Oversized solver request')
  const prev = queues.get(lean)
  let release!: () => void
  const lock = new Promise<void>((done) => {
    release = done
  })
  queues.set(lean, lock)
  try {
    await prev
    const remaining = deadline - Date.now()
    if (remaining <= 0) throw new SolverError('LEAN_TIMEOUT', 'Lean solver queue timed out')
    let server = servers.get(lean)
    if (!server || server.stopped) {
      server = start(lean)
      servers.set(lean, server)
    }
    return await server.send(id, line, remaining)
  } finally {
    release()
    if (queues.get(lean) === lock) queues.delete(lean)
  }
}

type Problem = Pick<FormulaBundle, 'vars' | 'domain' | 'pre'> & { goals: Model['pre'][] }

export function problem(p: Problem, interval?: [number, number]) {
  const columns = p.vars.map((v) => ({ kind: v.kind, fixed: (v.literals ?? v.values)?.map(String) ?? null }))
  return { columns, domain: p.domain, pre: p.pre, goals: p.goals, interval: interval ?? null }
}

export async function solve(p: Problem, lean: string, timeout: number, interval?: [number, number]) {
  const data = problem(p, interval)
  const result = await request(lean, timeout, data)
  return validateProposal(result, data.columns.length, p.goals.length)
}

export function propose(ir: Model, lean: string, timeout: number, interval?: [number, number]) {
  const b = formulas(ir)
  return solve({ ...b, goals: b.obligations.map((o) => o.formula) }, lean, timeout, interval)
}

export type Summary = Pick<Recurrence, 'rank' | 'summary'>

export function equation(r: Recurrence) {
  const step = r.cases[0].result
  const base = r.cases[1].result
  if (Array.isArray(step) || !Array.isArray(base)) throw new InvalidCore('Missing loop equations')
  return { args: step.args, base, boolean: r.boolean }
}

export async function inferLoops(loops: Recurrence[], lean: string, timeout: number) {
  const data = loops.map(equation)
  const values = await request(lean, timeout, { loops: data })
  if (!Array.isArray(values) || values.length !== loops.length)
    throw new InvalidCore('Unexpected recurrence count')
  return values.map((value: Summary, i) => {
    if (!value || typeof value !== 'object') throw new InvalidCore('Missing recurrence summary')
    const { rank, summary } = value
    const count = loops[i].arity
    if (!index(rank, count)) throw new InvalidCore('Invalid recurrence rank')
    try {
      render({ id: 0, count, goals: [{ suffix: 'goal0', formula: summary }] })
    } catch {
      throw new InvalidCore('Invalid recurrence summary')
    }
    return { rank, summary }
  })
}
