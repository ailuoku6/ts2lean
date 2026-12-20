import Std
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

theorem TSLean.F0_feasible : ∃ v0 v1 : Int, (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) ∧ (((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0)))) := by
  refine ⟨(0 : Int), (0 : Int), ?_⟩
  decide
#print axioms TSLean.F0_feasible

theorem TSLean.F0_goal0 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((0 : Int) = (0 : Int))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal0

theorem TSLean.F0_goal1 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((v0 ≥ (0 : Int)) → ((0 : Int) = (0 : Int)))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal1

theorem TSLean.F0_goal2 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((0 : Int) = (0 : Int))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal2

theorem TSLean.F0_goal3 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → (((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal3

theorem TSLean.F0_goal4 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ (v1 ≥ (0 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal4

theorem TSLean.F0_goal5 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → (((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) → ((0 : Int) = (0 : Int)))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal5

theorem TSLean.F0_goal6 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0))) → (((-9007199254740991 : Int) ≤ (v0 - v1)) ∧ ((v0 - v1) ≤ (9007199254740991 : Int))))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal6

theorem TSLean.F0_goal7 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0))) → True)) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal7

theorem TSLean.F0_goal8 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0))) → (((0 : Int) = (0 : Int)) ∧ ((v0 - v1) ≥ (0 : Int))))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal8

theorem TSLean.F0_goal9 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0))) → (((-9007199254740991 : Int) ≤ (v0 - v1)) ∧ ((v0 - v1) ≤ (9007199254740991 : Int))))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal9

theorem TSLean.F0_goal10 (v0 v1 : Int) : (((((-9007199254740991 : Int) ≤ v0) ∧ (v0 ≤ (9007199254740991 : Int))) ∧ (((-9007199254740991 : Int) ≤ v1) ∧ (v1 ≤ (9007199254740991 : Int)))) → ((((v0 ≥ (0 : Int)) ∧ (v0 ≤ (1000000 : Int))) ∧ ((v1 ≥ (0 : Int)) ∧ (v1 ≤ v0))) → (((0 : Int) = (0 : Int)) ∧ (((0 : Int) = (0 : Int)) ∧ ((¬ ((0 : Int) = (0 : Int))) ∨ ((v0 - v1) = (v0 - v1))))))) := by
  first | omega | grind | decide
#print axioms TSLean.F0_goal10

