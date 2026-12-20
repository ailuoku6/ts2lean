import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F0_feasible : ∃ _v0 _v1 : Int, (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) ∧ (((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0)))) := by
  refine ⟨(0 : Int), (0 : Int), ?_⟩
  decide
#print axioms TSLean.F0_feasible

theorem TSLean.F0_goal0 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((0 : Int) = (0 : Int))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal0

theorem TSLean.F0_goal1 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((_v0 ≥ (0 : Int)) → ((0 : Int) = (0 : Int)))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal1

theorem TSLean.F0_goal2 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((0 : Int) = (0 : Int))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal2

theorem TSLean.F0_goal3 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → (((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal3

theorem TSLean.F0_goal4 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ (_v1 ≥ (0 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal4

theorem TSLean.F0_goal5 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → (((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal5

theorem TSLean.F0_goal6 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0))) → (((-9007199254740991 : Int) ≤ (_v0 - _v1)) ∧ ((_v0 - _v1) ≤ (9007199254740991 : Int))))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal6

theorem TSLean.F0_goal7 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0))) → True)) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal7

theorem TSLean.F0_goal8 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0))) → (((0 : Int) = (0 : Int)) ∧ ((_v0 - _v1) ≥ (0 : Int))))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal8

theorem TSLean.F0_goal9 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0))) → (((-9007199254740991 : Int) ≤ (_v0 - _v1)) ∧ ((_v0 - _v1) ≤ (9007199254740991 : Int))))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal9

theorem TSLean.F0_goal10 (_v0 _v1 : Int) : (((((-9007199254740991 : Int) ≤ _v0) ∧ (_v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ _v1) ∧ (_v1 ≤ (9007199254740991 : Int)))) → ((((_v0 ≥ (0 : Int)) ∧ (_v0 ≤ (1000000 : Int))) ∧ ((_v1 ≥ (0 : Int)) ∧ (_v1 ≤ _v0))) → (((0 : Int) = (0 : Int)) ∧ (((0 : Int) = (0 : Int)) ∧ ((¬ ((0 : Int) = (0 : Int))) ∨ ((_v0 - _v1) = (_v0 - _v1))))))) := by
  first | decide | omega | grind | (simp_all <;> omega)
#print axioms TSLean.F0_goal10

