import Std

-- Candidate values for existential goals in structural proofs and offline
-- emission. An instance cannot prove feasibility, only supply a term.
namespace TsSearch
class Seed (α : Type) where
  get : Bool → α

instance : Seed Int := ⟨fun high => if high then 1 else 0⟩
instance : Seed Bool := ⟨id⟩
instance : Seed Unit := ⟨fun _ => ()⟩
instance : Seed Prop := ⟨fun _ => False⟩
instance {α : Type} : Seed (List α) := ⟨fun _ => []⟩
instance {α : Type} : Seed (Option α) := ⟨fun _ => none⟩
instance {α β : Type} [Seed β] : Seed (α → β) := ⟨fun h _ => Seed.get h⟩
instance {α β : Type} [Seed α] [Seed β] : Seed (α × β) :=
  ⟨fun h => (Seed.get h, Seed.get h)⟩

scoped macro "ts_feasible" : tactic => `(tactic|
  first
  | (repeat' refine Exists.intro (Seed.get false) ?_)
    first | decide | (simp [Seed.get] <;> grind) | grind
  | (repeat' refine Exists.intro (Seed.get true) ?_)
    decide
  | omega)

-- A countdown accumulator may require the triangular-number identity.
-- Conversion from truncated division is justified separately at both ends.
scoped macro "ts_step " n:ident : tactic => `(tactic|
  first
  | rfl
  | omega
  | grind
  | have pos : $n > 0 := by omega
    have eqn : Int.tdiv ($n*($n+1)) 2 = $n + Int.tdiv (($n-1)*($n-1+1)) 2 := by
      have h1 : 0 ≤ $n*($n+1) := Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ ($n-1)*($n-1+1) := Int.mul_nonneg (by omega) (by omega)
      have h3 : $n*($n+1) = ($n-1)*($n-1+1)+2*$n := by grind
      rw [Int.tdiv_eq_ediv_of_nonneg h1, Int.tdiv_eq_ediv_of_nonneg h2]
      omega
    by_cases unit : $n = 1
    · subst $n; first | rfl | omega | grind
    · first | omega | grind)

end TsSearch
open scoped TsSearch
