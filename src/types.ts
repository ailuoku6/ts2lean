import type * as ts from 'typescript/unstable/ast'
import type { Checker } from 'typescript/unstable/sync'
import type { Source } from './public-types.js'

export type { Kind } from './core/formula.js'
export type FunctionNode = ts.FunctionDeclaration | ts.ArrowFunction | ts.MethodDeclaration
export interface Tag {
  tag: string
  text: string
  node: ts.JSDocTag
  start?: number
  end?: number
  expr?: ts.Expression
  checker?: Checker
}
export interface Target {
  fn: ts.Node
  tags: Tag[]
  name: string
  source: Source
  error?: string
  invalid?: string
  errorAt?: Source
}
