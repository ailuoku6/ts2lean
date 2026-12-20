import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F2_feasible : ∃ _v0 : Int, ((_v0 = (0 : Int)) ∨ (_v0 = (1 : Int))) := by
  refine ⟨(0 : Int), ?_⟩
  decide
#print axioms TSLean.F2_feasible

theorem TSLean.F2_goal0 (_v0 : Int) : (((_v0 = (0 : Int)) ∨ (_v0 = (1 : Int))) → True) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F2_goal0

