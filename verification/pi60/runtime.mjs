// Only the checked-in local extracts and their contracts are executed here.
// No original Pi modules, native dependencies or report-supplied code are imported.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import * as targets from './cases.ts'

export const cases = JSON.parse(readFileSync(new URL('cases.json', import.meta.url), 'utf8'))

// Restore numbers and nullable records from the scalar counterexample columns.
function decode({ inputs, witness }) {
  const result = Object.create(null)
  for (const { name, kind } of inputs) {
    if (!Object.hasOwn(witness, name) || kind === 'utf16Length') continue
    let v = witness[name]
    if (kind === 'tag') {
      if (v === 'present') continue
      assert.ok(v === 'null' || v === 'undefined')
      v = v === 'null' ? null : undefined
    } else if (kind === 'number') {
      v = Number(v)
      assert.ok(Number.isSafeInteger(v))
    } else assert.ok(kind === 'string' || kind === 'boolean', kind)
    const path = name.replace(/\$tag$/, '').split('.')
    const last = path.pop()
    let parent = result
    for (const part of path) {
      if (!Object.hasOwn(parent, part)) parent[part] = Object.create(null)
      parent = parent[part]
    }
    parent[last] = v
  }
  return result
}

export function compare(c, proof) {
  const bindings = proof ? decode(proof) : c.example.bindings
  let params = c.params
  while (params.includes('{')) params = params.replace(/\{[^{}]*\}/g, 'record')
  const names = params.split(',').map((p) => p.split(':')[0].trim())
  const args = names.map((name) => bindings[name])
  const before = targets[c.name + '_before'](...args)
  const after = targets[c.name + '_after'](...args)
  // Contracts are local JS expressions from the pinned test manifest.
  const pre = Function(...names, 'return (' + (c.requires ?? 'true') + ')')
  const post = Function(...names, 'r', 'return (' + c.prove + ')')
  assert.equal(pre(...args), true, c.name + ' precondition')
  if (!proof) assert.equal(after, c.example.expected, c.name + ' expected value')
  const readable = JSON.parse(JSON.stringify(bindings, (_k, v) => (v === undefined ? '<undefined>' : v)))
  return {
    bindings: readable,
    before,
    after,
    violated: post(...args, before) === false,
    corrected: post(...args, after) === true,
  }
}
