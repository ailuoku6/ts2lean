import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F1_feasible : ∃ _v0 : Int, True := by
  refine ⟨(0 : Int), ?_⟩
  decide
#print axioms TSLean.F1_feasible

theorem TSLean.F1_goal0 (_v0 : Int) : True := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F1_goal0

theorem TSLean.F1_goal1 (_v0 : Int) : (((0 : Int) = (0 : Int)) ∧ (((0 : Int) = (0 : Int)) ∧ ((¬ ((0 : Int) = (0 : Int))) ∨ ((_v0 + (1 : Int)) = (_v0 + (1 : Int)))))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F1_goal1

