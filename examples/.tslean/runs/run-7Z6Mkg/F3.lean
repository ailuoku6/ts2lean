import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F3_feasible : ∃ _v0 : Int, ((_v0 = (0 : Int)) ∨ (_v0 = (1 : Int))) := by
  refine ⟨(0 : Int), ?_⟩
  decide
#print axioms TSLean.F3_feasible

theorem TSLean.F3_goal0 (_v0 : Int) : (((_v0 = (0 : Int)) ∨ (_v0 = (1 : Int))) → ((((0 : Int) = (0 : Int)) ∧ (_v0 = (1 : Int))) → ((List.erase (1 :: ([] : List Nat)) 1) = []))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F3_goal0

theorem TSLean.F3_goal1 (_v0 : Int) : (((_v0 = (0 : Int)) ∨ (_v0 = (1 : Int))) → ((¬ (((0 : Int) = (0 : Int)) ∧ (_v0 = (1 : Int)))) → ((List.erase (1 :: ([] : List Nat)) 1) = []))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F3_goal1

