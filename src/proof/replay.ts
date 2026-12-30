import type { Evidence } from '../core/cfg.js'
import { parseRegex, type Rx } from '../core/regex.js'
import { methods } from '../core/evidence.js'
import { units } from '../core/text.js'
import { InvalidCore } from '../core/validate.js'
function rx(t: Rx): string {
  switch (t.kind) {
    case 'alt':
    case 'seq':
      return '(.' + t.kind + ' ' + rx(t.left) + ' ' + rx(t.right) + ')'
    case 'empty':
    case 'start':
    case 'finish':
      return '.' + t.kind
    case 'boundary':
      return '(.boundary ' + t.positive + ')'
    case 'ahead':
    case 'behind':
      return '(.' + t.kind + ' ' + t.mask + ' ' + t.positive + ')'
    case 'star':
    case 'char':
      return '(.' + t.kind + ' ' + t.mask + ')'
  }
}
const list = (s: string) => '[' + units(s).join(',') + ']'
export function replay(e: Evidence, name: string) {
  let expression: string, expected: string
  if (e.kind === 'regex') {
    expression = 'run ' + rx(parseRegex(e.pattern, e.flags)) + ' ' + list(e.text)
    expected = String(e.matched)
  } else {
    if (!Object.hasOwn(methods, e.op)) throw new InvalidCore('Unknown text replay operation')
    expression = methods[e.op] + ' ' + [e.text, ...e.args].map(list).join(' ')
    expected =
      typeof e.result === 'boolean'
        ? String(e.result)
        : typeof e.result === 'string'
          ? list(e.result)
          : '[' + e.result.map(list).join(',') + ']'
  }
  return (
    'theorem ' +
    name +
    ' : Replay.' +
    expression +
    ' = ' +
    expected +
    ' := by decide +kernel\n#print axioms ' +
    name +
    '\n'
  )
}
