import type { Variable, Model } from '../core/formula.js'
import type { Definition } from '../core/program.js'
export interface Deduction {
  declarations: string[]
  theoremNames: string[]
  models: string[]
  vars: Variable[]
  dependencies: string[]
  core: boolean
  program?: Definition[]
  primary?: Model | Deduction
}
export interface Certified extends Deduction {
  program: Definition[]
}
export type ProofIR = Model | Deduction | Certified
