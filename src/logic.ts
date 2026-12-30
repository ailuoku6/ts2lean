import type { IR } from './core/formula.js'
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
