import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F1_feasible : ∃ v0 : Int, True := by
  refine ⟨(0 : Int), ?_⟩
  decide
#print axioms TSLean.F1_feasible

theorem TSLean.F1_goal0 (v0 : Int) : True := by
  first | omega | grind | decide
#print axioms TSLean.F1_goal0

theorem TSLean.F1_goal1 (v0 : Int) : (((0 : Int) = (0 : Int)) ∧ (((0 : Int) = (0 : Int)) ∧ ((¬ ((0 : Int) = (0 : Int))) ∨ ((v0 + (1 : Int)) = (v0 + (1 : Int)))))) := by
  first | omega | grind | decide
#print axioms TSLean.F1_goal1

