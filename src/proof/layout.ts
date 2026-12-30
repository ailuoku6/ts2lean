import type { Sort } from '../core/program.js'
export function typeOf(s: Sort): string {
  if (typeof s === 'string') return s === 'Number' ? 'Int' : s
  if ('list' in s) return '(List ' + typeOf(s.list) + ')'
  if ('promise' in s) return '(Option ' + typeOf(s.promise) + ')'
  return (
    '(' +
    s.fields
      .map(([, a]) => typeOf(a))
      .concat('Unit')
      .join(' × ') +
    ')'
  )
}
export function witness(s: Sort, i: number): string {
  if (typeof s === 'string') return s === 'Bool' ? String(!!i) : String(i)
  if ('list' in s) return '[]'
  if ('promise' in s) return 'none'
  return (
    '(' +
    s.fields
      .map(([, v]) => witness(v, i))
      .concat('()')
      .join(',') +
    ')'
  )
}
export const project = (i: number) => '.2'.repeat(i) + '.1'
export const range = (a: string) => '(-9007199254740991 ≤ ' + a + ' ∧ ' + a + ' ≤ 9007199254740991)'
export function domain(s: Sort, x: string): string[] {
  if (s === 'Number') return [range(x)]
  if (typeof s === 'string') return []
  if ('list' in s)
    return [
      x + '.length ≤ 4294967295',
      ...(s.list === 'Number' ? ['(' + x + '.all (fun v => decide ' + range('v') + ')) = true'] : []),
    ]
  if ('promise' in s) return s.promise === 'Number' ? [range('(' + x + '.getD 0)')] : []
  if (s.nullable) {
    const tag = x + project(0)
    return [
      '(' + s.nullable.map((n) => tag + ' = ' + n).join(' ∨ ') + ')',
      ...domain(s.fields[1][1], x + project(1)).map((test) => '(' + tag + ' = 0 → ' + test + ')'),
    ]
  }
  return s.fields.flatMap(([, a], i) => domain(a, x + project(i)))
}
