import type { Goal, RenderJob } from './render.js'
import type { IR, Model, Check, Event } from './types.js'
import type { Status } from './public-types.js'
// Only this closed expression language can cross the Lean printer boundary.
// Source identifiers and annotation text are never interpolated into Lean.
export const int = (x: string | number | bigint): IR => ['int', String(x)]
export const zero = int(0),
  yes: IR = ['true'],
  no: IR = ['false']
export const eq = (a: IR, b: IR): IR => ['=', a, b]
export const neg = (a: IR): IR => (a === yes ? no : a === no ? yes : ['not', a])
export const and = (...xs: IR[]): IR =>
  xs.reduce((a, b) => (a === no || b === no ? no : a === yes ? b : b === yes ? a : ['and', a, b]), yes)
export const or = (a: IR, b: IR): IR =>
  a === no ? b : b === no ? a : a === yes || b === yes ? yes : ['or', a, b]
export const implies = (a: IR, b: IR): IR => (a === yes ? b : ['implies', a, b])
export const ite = (a: IR, b: IR, c: IR): IR =>
  a === yes ? b : a === no ? c : b === c ? b : ['ite', a, b, c]
export const safe = (a: IR): IR =>
  and(['<=', int(-Number.MAX_SAFE_INTEGER), a], ['<=', a, int(Number.MAX_SAFE_INTEGER)])

function evalIR([op, a, b, c]: IR, env: bigint[]): bigint | boolean {
  const go = (t: IR) => evalIR(t, env)
  const integer = (t: IR) => go(t) as bigint
  switch (op) {
    case 'liveCount':
    case 'released': {
      const live = new Set()
      for (const { event, id } of a) event === 'acquire' ? live.add(id) : live.delete(id)
      return op === 'liveCount' ? BigInt(live.size) : live.size === 0
    }
    case 'int':
      return BigInt(a)
    case 'var':
      return env[a]
    case 'true':
      return true
    case 'false':
      return false
    case 'not':
      return !go(a)
    case 'and':
      return go(a) && go(b)
    case 'or':
      return go(a) || go(b)
    case 'implies':
      return !go(a) || go(b)
    case 'ite':
      return go(a) ? go(b) : go(c)
    case '=':
      return go(a) === go(b)
    case '+':
      return integer(a) + integer(b)
    case '-':
      return integer(a) - integer(b)
    case '*':
      return integer(a) * integer(b)
    case '/':
      return go(b) === 0n ? 0n : integer(a) / integer(b)
    case '%':
      return go(b) === 0n ? go(a) : integer(a) % integer(b)
    case '<':
      return go(a) < go(b)
    case '>':
      return go(a) > go(b)
    case '<=':
      return go(a) <= go(b)
    case '>=':
      return go(a) >= go(b)
    default:
      throw Error('Invalid IR operator')
  }
}

// Bounded search only supplies candidates. Lean independently checks witnesses.
// Absence of a counterexample never discharges a universal obligation.
export function search(ir: Model, interval?: [number, number]) {
  const { vars, domain, pre, checks } = ir
  const constants = new Set([0n, 1n, -1n, 2n, -2n])
  function collect(t: IR | Event[]) {
    if (t[0] === 'int') {
      const n = BigInt(t[1])
      for (const x of [n, n + 1n, n - 1n, -n]) constants.add(x)
    } else for (const child of t.slice(1)) if (Array.isArray(child)) collect(child as IR)
  }
  collect(pre)
  collect(domain)
  for (const c of checks) collect(c.goal)
  constants.add(9007199254740991n)
  constants.add(-9007199254740991n)
  const sets = vars.map((v) =>
    v.literals ? v.literals.map(BigInt) : v.values ? v.values.map(BigInt) : [...constants].slice(0, 64),
  )
  let feasible: bigint[] | undefined
  let count = 0
  const row: bigint[] = []
  function visit(i: number): { row: bigint[]; index: number } | undefined {
    if (count >= 4096) return
    if (vars[i]?.kind === 'utf16Length') {
      row[i] = BigInt(decodeText(row[i - 1]).length)
      return visit(i + 1)
    }
    if (i < sets.length) {
      for (const x of sets[i]) {
        if (vars[i].kind === 'string' && (x < 0n || x.toString(2).length > 4112)) continue
        row[i] = x
        const hit = visit(i + 1)
        if (hit) return hit
        if (count >= 4096) break
      }
      return
    }
    count++
    if (!evalIR(domain, row)) return
    if (!feasible && evalIR(pre, row)) feasible = row.slice()
    const index = checks.findIndex((c) => !evalIR(c.goal, row))
    if (index !== -1) return { row: row.slice(), index }
  }
  // A depth-first search can exhaust its budget before the first item
  // changes. Try both uniform endpoints for numeric batches first. The
  // original domain and Lean witness check still apply to every candidate.
  if (interval && vars.length && vars.every((v) => v.kind === 'number')) {
    for (const endpoint of interval) {
      for (let i = 0; i < vars.length; i++) row[i] = BigInt(endpoint)
      const hit = visit(vars.length)
      if (hit) return { feasible, hit }
    }
  }
  const hit = visit(0)
  return { feasible, hit }
}

function decodeText(id: bigint) {
  let value = ''
  while (id > 0n) {
    id--
    value = String.fromCharCode(Number(id % 65536n)) + value
    id /= 65536n
  }
  return value
}
export function emit(ir: Model, id: number, interval?: [number, number]) {
  const { feasible, hit } = search(ir, interval)
  const goals: Goal[] = []
  const domain = and(ir.domain, ir.pre)
  let expected: { status: Status; witness?: Record<string, string | boolean>; issue?: Check }
  if (hit) {
    const issue = ir.checks[hit.index]
    const witnessValues = Object.fromEntries(
      ir.vars.map((v, i) => [
        v.name,
        v.kind === 'string'
          ? decodeText(hit.row[i])
          : v.kind === 'tag'
            ? ['present', 'null', 'undefined'][Number(hit.row[i])]
            : v.kind === 'boolean'
              ? hit.row[i] === 1n
              : String(hit.row[i]),
      ]),
    )
    goals.push({
      suffix: 'counterexample',
      formula: and(ir.domain, neg(issue.goal)),
      row: hit.row.map(String),
    })
    expected = {
      status: issue.code === 'UNROLL_LIMIT' ? 'unknown' : 'counterexample',
      witness: witnessValues,
      issue,
    }
  } else {
    if (feasible) goals.push({ suffix: 'feasible', formula: domain, row: feasible.map(String) })
    else goals.push({ suffix: 'empty', formula: neg(domain) })
    ir.checks.forEach((c, i) => {
      if (feasible || c.phase === 'pre')
        goals.push({ suffix: 'goal' + i, formula: implies(ir.domain, c.goal) })
    })
    expected = { status: feasible ? 'verified' : 'vacuous' }
  }
  const job: RenderJob = { id, count: ir.vars.length, goals }
  const theorems = goals.map((g) => 'ts2lean.F' + id + '_' + g.suffix)
  return { job, theorems, expected }
}
