import { units } from './text.js'

export type Rx =
  | { kind: 'start' | 'finish' | 'empty' }
  | { kind: 'boundary'; positive: boolean }
  | { kind: 'ahead' | 'behind'; mask: bigint; positive: boolean }
  | { kind: 'char' | 'star'; mask: bigint }
  | { kind: 'seq' | 'alt'; left: Rx; right: Rx }

const bit = (n: number) => 1n << BigInt(n)
const all = bit(128) - 1n
const word = (n: number) => n === 95 || (n >= 48 && n <= 57) || (n >= 65 && n <= 90) || (n >= 97 && n <= 122)
const has = (mask: bigint, n: number | undefined) => n !== undefined && (mask & bit(n)) !== 0n

export class UnsupportedModel extends Error {}
function reject(): never {
  throw new UnsupportedModel('Expected a supported stateless ASCII regular expression')
}
export function parseRegex(pattern: string, flags: '' | 'i'): Rx {
  if (pattern.length > 2048 || /[^\x00-\x7f]/.test(pattern) || (flags !== '' && flags !== 'i')) reject()
  let i = 0
  const take = (s: string) => (pattern.startsWith(s, i) ? ((i += s.length), true) : false)
  function fold(mask: bigint) {
    if (flags === 'i')
      for (let n = 65; n <= 90; n++) if (has(mask, n) || has(mask, n + 32)) mask |= bit(n) | bit(n + 32)
    return mask
  }
  function literal(inClass: boolean): bigint {
    if (i >= pattern.length) reject()
    if (!take('\\')) {
      const c = pattern[i++]
      if (!inClass && '*+?()[]{}|^$'.includes(c)) reject()
      return bit(c.charCodeAt(0))
    }
    const e = pattern[i++]
    if (!e) reject()
    if ('dDwWsS'.includes(e)) {
      let mask = 0n
      for (let n = 0; n < 128; n++)
        if (
          e.toLowerCase() === 'd'
            ? n >= 48 && n <= 57
            : e.toLowerCase() === 's'
              ? n === 32 || (n >= 9 && n <= 13)
              : word(n)
        )
          mask |= bit(n)
      return e === e.toLowerCase() ? mask : all ^ mask
    }
    if ('nrtfv'.includes(e)) return bit([10, 13, 9, 12, 11]['nrtfv'.indexOf(e)])
    if (!'\\^$.|?*+()[]{}-/'.includes(e)) reject()
    return bit(e.charCodeAt(0))
  }
  function character() {
    if (take('.')) return all ^ bit(10) ^ bit(13)
    if (!take('[')) return fold(literal(false))
    const neg = take('^')
    let mask = 0n
    while (!take(']')) {
      const l = literal(true)
      if (pattern[i] === '-' && pattern[i + 1] !== ']') {
        i++
        const r = literal(true)
        if (l > r || l & (l - 1n) || r & (r - 1n)) reject()
        mask |= (r << 1n) - l
      } else mask |= l
    }
    return fold(mask) ^ (neg ? all : 0n)
  }
  function pair(kind: 'seq' | 'alt', nodes: Rx[]): Rx {
    if (!nodes.length) return { kind: 'empty' }
    if (nodes.length === 1) return nodes[0]
    const mid = nodes.length >> 1
    return { kind, left: pair(kind, nodes.slice(0, mid)), right: pair(kind, nodes.slice(mid)) }
  }
  function group(depth: number): Rx {
    if (depth > 32) reject()
    const alts: Rx[] = []
    do {
      const seq: Rx[] = []
      while (i < pattern.length && pattern[i] !== ')' && pattern[i] !== '|') {
        let atom: Rx,
          repeat = false
        if (take('^')) atom = { kind: 'start' }
        else if (take('$')) atom = { kind: 'finish' }
        else if (take('\\b') || take('\\B')) atom = { kind: 'boundary', positive: pattern[i - 1] === 'b' }
        else if (take('(')) {
          if (take('?:') || pattern[i] !== '?') atom = group(depth + 1)
          else {
            i++
            const behind = take('<')
            const positive = take('=')
            if (!positive && !take('!')) reject()
            atom = { kind: behind ? 'behind' : 'ahead', positive, mask: character() }
          }
          if (!take(')')) reject()
        } else {
          atom = { kind: 'char', mask: character() }
          repeat = true
        }
        if (repeat && atom.kind === 'char') {
          if (take('*')) atom = { kind: 'star', mask: atom.mask }
          else if (take('+')) atom = { kind: 'seq', left: atom, right: { kind: 'star', mask: atom.mask } }
          else if (take('?')) atom = { kind: 'alt', left: atom, right: { kind: 'empty' } }
        }
        seq.push(atom)
      }
      alts.push(pair('seq', seq))
    } while (take('|'))
    return pair('alt', alts)
  }
  const rx = group(0)
  if (i !== pattern.length) reject()
  return rx
}

export function matches(rx: Rx, text: string): boolean {
  const xs = units(text)
  if (xs.length > 256 || xs.some((n) => n > 127)) reject()
  function step(rx: Rx, start: Set<number>): Set<number> {
    if (rx.kind === 'seq') return step(rx.right, step(rx.left, start))
    if (rx.kind === 'alt') return new Set([...step(rx.left, start), ...step(rx.right, start)])
    const result = new Set<number>()
    for (const i of start) {
      switch (rx.kind) {
        case 'char':
          if (has(rx.mask, xs[i])) result.add(i + 1)
          break
        case 'star': {
          let j = i
          while (!result.has(j)) {
            result.add(j)
            if (!has(rx.mask, xs[j])) break
            j++
          }
          break
        }
        case 'start':
          if (i === 0) result.add(i)
          break
        case 'finish':
          if (i === xs.length) result.add(i)
          break
        case 'empty':
          result.add(i)
          break
        case 'boundary':
          if ((word(xs[i - 1]) !== word(xs[i])) === rx.positive) result.add(i)
          break
        case 'ahead':
        case 'behind':
          if (has(rx.mask, xs[rx.kind === 'ahead' ? i : i - 1]) === rx.positive) result.add(i)
          break
      }
    }
    return result
  }
  return step(rx, new Set(Array.from({ length: xs.length + 1 }, (_, i) => i))).size !== 0
}
