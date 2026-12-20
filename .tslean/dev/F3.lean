import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F3_feasible : ∃ v0 : Int, ((v0 = (0 : Int)) ∨ (v0 = (1 : Int))) := by
  refine ⟨(0 : Int), ?_⟩
  decide
#print axioms TSLean.F3_feasible

theorem TSLean.F3_goal0 (v0 : Int) : (((v0 = (0 : Int)) ∨ (v0 = (1 : Int))) → ((((0 : Int) = (0 : Int)) ∧ (v0 = (1 : Int))) → True)) := by
  first | omega | grind | decide
#print axioms TSLean.F3_goal0

theorem TSLean.F3_goal1 (v0 : Int) : (((v0 = (0 : Int)) ∨ (v0 = (1 : Int))) → ((¬ (((0 : Int) = (0 : Int)) ∧ (v0 = (1 : Int)))) → True)) := by
  first | omega | grind | decide
#print axioms TSLean.F3_goal1

