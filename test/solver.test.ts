import assert from 'node:assert/strict'
import { test } from 'node:test'
import { execFileSync, spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { emit } from '../dist/proof/bundle.js'
import { render } from '../dist/render.js'
import { verify } from '../dist/index.js'
import { auditOutput } from '../dist/lean.js'
import { solve, validateProposal } from '../dist/proof/solver.js'
import type { IR, Model } from '../dist/core/formula.js'
import { textId } from '../dist/core/text.js'
import { checked, fixture } from './pair-helpers.ts'

const lean = process.env.TS2LEAN_LEAN || 'lean'

test('joint branch search handles wide text, tags, and independent integer bounds', async () => {
  const contract = `/**
    * @requires ((key === "🌐cold" && version === undefined) || (key === "hot" && version !== undefined && version >= 13)) && (rev === undefined || rev >= 211) && limit > 997
    * @prove r => r === (version !== rev)
    */`
  const params = '(key:string, version:number|undefined, rev:number|undefined, limit:number)'
  const r = await verify(
    fixture(`
    ${contract}
    export function stale${params} { return key === "hot" && version !== rev }
    ${contract}
    export function changed${params} { return version !== rev }
  `),
  )
  const [bad, fixed] = r.proofs
  assert.equal(bad.status, 'counterexample', JSON.stringify(r.diagnostics))
  assert.equal(bad.violation?.code, 'CONTRACT_FAILED')
  assert.equal(bad.witness?.key, '🌐cold')
  assert.equal(bad.witness?.['key.length'], '6')
  assert.equal(bad.witness?.['version$tag'], 'undefined')
  assert.ok(Number(bad.witness?.rev) >= 211)
  assert.ok(Number(bad.witness?.limit) > 997)
  assert.equal(auditOutput(readFileSync(bad.log!, 'utf8'), bad.theorems!), null)
  checked(fixed)
})

test('Lean targets pre-safety outside the final precondition and respects fixed values', async () => {
  const vars = [
    { kind: 'string', name: 's', literals: [String(textId('a')), String(textId('ab'))] },
    { kind: 'utf16Length', name: 's.length' },
    { kind: 'tag', name: 't', values: [0, 2] },
  ]
  const result = await solve(
    {
      vars,
      domain: ['true'],
      pre: ['=', ['var', 2], ['int', '0']],
      goals: [['implies', ['=', ['var', 1], ['int', '2']], ['not', ['=', ['var', 2], ['int', '2']]]]],
    },
    lean,
    30000,
  )
  assert.equal(result.kind, 'refute')
  assert.deepEqual(result.row, [String(textId('ab')), '2', '2'])
  const impossible = await solve(
    { vars, domain: ['true'], pre: ['=', ['var', 2], ['int', '1']], goals: [] },
    lean,
    30000,
  )
  assert.equal(impossible.kind, 'empty')
  assert.equal(impossible.row, null)
})

test('Lean keeps disjunctions and consequents out of unconditional interval hints', async () => {
  const result = await solve(
    {
      vars: ['a', 'b'].map((name) => ({ name, kind: 'bigint' })),
      domain: ['true'],
      pre: ['true'],
      goals: [
        [
          'implies',
          ['or', ['=', ['var', 0], ['int', '3']], ['=', ['var', 0], ['int', '7']]],
          [
            'and',
            ['=', ['var', 1], ['var', 1]],
            ['=', ['*', ['var', 0], ['var', 1]], ['*', ['var', 0], ['var', 1]]],
          ],
        ],
      ],
    },
    lean,
    30000,
  )
  assert.equal(result.kind, 'prove')
  assert.deepEqual(result.hints, [])
})
test('Lean proves asymmetric signed products and rejects a bad bound and unsafe arithmetic', async () => {
  const r = await verify(
    fixture(`
  /**
   * @requires -8 < x && x <= 3 && y >= -5 && 12 > y
   * @prove r => r >= -77 && r <= 35
   */
  export function signed(x:number,y:number){return x*y}
  /**
   * @requires -8 < x && x <= 3 && y >= -5 && 12 > y
   * @prove r => r >= -76
   */
  export function tight(x:number,y:number){return x*y}
  /**
   * @requires x >= 2 && x <= 4 && y >= 1 && y <= 4503599627370496
   * @prove r => r > 0
   */
  export function overflow(x:number,y:number){return x*y}
  `),
  )
  const [good, tight, overflow] = r.proofs
  checked(good)
  assert(good.theorems?.includes('RuleCert.product_box'))
  assert.match(
    readFileSync(good.leanFile!, 'utf8'),
    /RuleCert.product_box _v0 _v1 \(-7\) \(3\) \(-5\) \(11\)/,
  )
  assert.equal(tight.status, 'counterexample')
  assert.equal(tight.violation?.code, 'CONTRACT_FAILED')
  assert.equal(Number(tight.witness?.x) * Number(tight.witness?.y), -77)
  assert.equal(overflow.status, 'counterexample')
  assert.equal(overflow.violation?.code, 'UNSAFE_INTEGER')
})

test('an unsuccessful feasibility search cannot certify an empty domain', async () => {
  // Both 7 and -7 satisfy this precondition. The linear candidate search
  // does not solve arbitrary quadratic equations.
  const r = await verify(
    fixture(`
    /**
     * @requires x*x === 49n
     * @prove r => r === x
     */
    export function root(x:bigint){return x}
  `),
  )
  const result = r.proofs[0]
  assert.equal(result.status, 'unknown', JSON.stringify(result.diagnostic))
  assert.match(result.diagnostic!.message, /no feasible witness.*could not prove the input domain empty/)
  assert.equal(r.ok, false)
})

test('Lean integer bounds agree with both comparison orientations and polarities', async () => {
  const vars = [
    { name: 'x', kind: 'bigint' },
    { name: 'y', kind: 'bigint' },
  ]
  for (const op of ['<', '>', '<=', '>=', '='] as const)
    for (const reversed of [true, false])
      for (const truth of [true, false]) {
        const test: IR = reversed ? [op, ['int', '-2'], ['var', 0]] : [op, ['var', 0], ['int', '-2']]
        const goal: IR = [
          'implies',
          truth ? test : ['not', test],
          ['<=', ['*', ['var', 0], ['var', 1]], ['int', '40']],
        ]
        const domain: IR = [
          'and',
          ['and', ['<=', ['int', '-4'], ['var', 0]], ['<=', ['var', 0], ['int', '0']]],
          ['=', ['var', 1], ['int', '2']],
        ]
        const result = await solve({ vars, domain, pre: ['true'], goals: [goal] }, lean, 30000)
        const feasible = [-4, -3, -2, -1, 0].filter((x) => {
          const [a, b] = reversed ? [-2, x] : [x, -2]
          return { '<': a < b, '>': a > b, '<=': a <= b, '>=': a >= b, '=': a === b }[op] === truth
        })
        assert.deepEqual(result.hints, [
          [0, 0, 1, [String(Math.min(...feasible)), String(Math.max(...feasible)), '2', '2']],
        ])
      }
})

test('invalid solver proposals cannot inject tactics, drop obligations or select an unknown column', () => {
  const good = { kind: 'refute', leak: null, index: 0, row: ['3'], hints: [], probes: 1 }
  for (const patch of [
    { kind: 'verified' },
    { index: 1 },
    { leak: -1 },
    { row: [] },
    { row: ['0) (by trivial'] },
    { row: ['-3\n'] },
    { kind: 'prove', index: null, hints: [[0, 0, 1, ['1', '2', '3', '4']]] },
    { kind: 'prove', index: null, hints: [[0, 0, 0, ['1', '2', '3', 'by omega']]] },
    { kind: 'empty', index: null },
    { probes: 4097 },
  ])
    assert.throws(() => validateProposal({ ...good, ...patch }, 1, 1))
})

test('Lean evaluates signed division and remainder, trace release and branch guards', async () => {
  const goals: IR[] = [
    ['=', ['/', ['int', '-7'], ['int', '3']], ['int', '-2']],
    ['=', ['%', ['int', '-7'], ['int', '3']], ['int', '-1']],
    ['=', ['%', ['int', '-7'], ['int', '0']], ['int', '-7']],
    ['ite', ['released', []], ['true'], ['false']],
    [
      '=',
      ['liveCount', [{ event: 'acquire', id: 1, source: { file: 't', line: 1, column: 1 } }]],
      ['int', '1'],
    ],
    ['false'],
  ]
  const value = await solve({ vars: [], domain: ['true'], pre: ['true'], goals }, lean, 30000)
  assert.equal(value.index, goals.length - 1)
  assert.deepEqual(value.row, [])
  const source = { file: 't', line: 1, column: 1 }
  const leak = await solve(
    {
      vars: [],
      domain: ['true'],
      pre: ['true'],
      goals: [
        [
          'implies',
          ['true'],
          [
            'released',
            [
              { event: 'acquire', id: 1, source },
              { event: 'acquire', id: 2, source },
              { event: 'release', id: 1, source },
            ],
          ],
        ],
      ],
    },
    lean,
    30000,
  )
  assert.equal(leak.leak, 1)
})

test('the solver has no TypeScript fallback on unavailable Lean', async () => {
  await assert.rejects(
    solve({ vars: [], domain: ['true'], pre: ['true'], goals: [['false']] }, 'missing-ts2lean-solver', 5000),
    /ENOENT|solver exited/,
  )
})

test('standalone emit defers feasibility, signed products and recurrence synthesis to Lean', async () => {
  const loops = readFileSync(new URL('../examples/contracts.ts', import.meta.url), 'utf8').split(
    'type Account',
  )[0]
  const r = await verify({
    ...fixture(
      loops +
        `/**
     * @requires x >= 3 && x <= 12 && y >= -5 && y < -1
     * @prove r => r >= -60 && r <= -6
     */
    export function product(x:number,y:number){return x*y}`,
    ),
    command: 'emit',
    lean: 'missing-lean-for-emit',
  })
  assert.equal(r.proofs.length, 2)
  for (const p of r.proofs) {
    assert.equal(p.status, 'emitted')
    assert.equal(p.log, undefined)
    const code = readFileSync(p.leanFile!, 'utf8')
    assert.match(code, /ts_find "/)
    assert.doesNotMatch(code, /main\.ts/)
    const log = execFileSync(lean, ['-DwarningAsError=true', p.leanFile!], {
      encoding: 'utf8',
      timeout: 120000,
      stdio: 'pipe',
    })
    assert.equal(auditOutput(log, p.theorems!), null, log)
  }
})

test('a solver timeout does not affect the next request', async () => {
  const p = { vars: [], domain: ['true'] as IR, pre: ['true'] as IR, goals: [] }
  await assert.rejects(solve(p, lean, 0), { code: 'LEAN_TIMEOUT' })
  assert.equal((await solve(p, lean, 30000)).kind, 'prove')
})

test('a well-formed but false solver proposal still fails its original Lean obligation', () => {
  const m: Model = {
    vars: [{ name: 'x', kind: 'bigint' }],
    domain: ['true'],
    pre: ['true'],
    kind: 'business',
    models: [],
    recurrences: [],
    checks: [
      {
        phase: 'post',
        code: 'CONTRACT_FAILED',
        source: { file: 't', line: 1, column: 1 },
        goal: ['=', ['var', 0], ['int', '0']],
        origin: { owner: 'f', obligation: 0 },
      },
    ],
  }
  // The input 0 satisfies the goal, but the universally quantified claim is false.
  const common = { probes: 1, hints: [], leak: null }
  const bad = [
    emit(m, 0, { ...common, kind: 'refute', row: ['0'], index: 0 }),
    emit(m, 1, { ...common, kind: 'prove', row: ['0'], index: null }),
    emit(m, 2, { ...common, kind: 'empty', row: null, index: null }),
  ]
  const input = bad
    .map(({ job }, i) => render(job).replace(/^import Std\n/, i ? '' : 'import Std\n'))
    .join('\n')
  const result = spawnSync(lean, ['-DwarningAsError=true', '--stdin'], {
    input,
    encoding: 'utf8',
    timeout: 120000,
  })
  assert.equal(result.error, undefined)
  assert.notEqual(result.status, 0)
  for (const suffix of ['0_counterexample', '1_goal0', '2_empty']) {
    const line = result.stdout.split('\n').find((s) => s.startsWith("'ts2lean.F" + suffix + "' "))
    assert.match(line ?? '', /sorryAx/, result.stdout)
  }
  assert.match(result.stdout, /'ts2lean.F1_feasible' does not depend on any axioms/)
})
