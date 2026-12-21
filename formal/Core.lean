import Std
set_option autoImplicit false
namespace TsCore

-- Total correctness for a deterministic state machine. The state may itself
-- contain a heap. An assertion has no successful execution if its guard fails.
inductive Cmd (S : Type) where
  | assign (f : S → S)
  | guard (p : S → Prop)
  | seq (a b : Cmd S)
  | branch (p : S → Prop) (a b : Cmd S)
  | loop (p inv : S → Prop) (rank : S → Nat) (body : Cmd S)

variable {S : Type}
inductive Runs : Cmd S → S → S → Prop where
  | assign (f : S → S) (s) : Runs (.assign f) s (f s)
  | guard {p s} : p s → Runs (.guard p) s s
  | seq {a b s t u} : Runs a s t → Runs b t u → Runs (.seq a b) s u
  | left {p a b s t} : p s → Runs a s t → Runs (.branch p a b) s t
  | right {p a b s t} : ¬ p s → Runs b s t → Runs (.branch p a b) s t
  | done {p i r b s} : ¬ p s → Runs (.loop p i r b) s s
  | more {p i r b s t u} : p s → Runs b s t → Runs (.loop p i r b) t u → Runs (.loop p i r b) s u

def wp : Cmd S → (S → Prop) → S → Prop
  | .assign f, q, s => q (f s)
  | .guard p, q, s => p s ∧ q s
  | .seq a b, q, s => wp a (wp b q) s
  | .branch p a b, q, s => (p s → wp a q s) ∧ (¬ p s → wp b q s)
  | .loop p i r b, q, s => i s ∧
    (∀ x, i x → p x → wp b (fun y => i y ∧ r y < r x) x) ∧
    (∀ x, i x → ¬ p x → q x)

theorem sound (c : Cmd S) (q : S → Prop) (s : S) (h : wp c q s) :
    ∃ t, Runs c s t ∧ q t := by
  induction c generalizing s q with
  | assign f => exact ⟨_, .assign f s, h⟩
  | guard p => exact ⟨_, .guard h.1, h.2⟩
  | seq a b ha hb =>
    obtain ⟨t, first, rest⟩ := ha (wp b q) s h
    obtain ⟨u, second, ok⟩ := hb q t rest
    exact ⟨_, .seq first second, ok⟩
  | branch p a b ha hb =>
    by_cases g : p s
    · obtain ⟨t, run, ok⟩ := ha q s (h.1 g)
      exact ⟨_, .left g run, ok⟩
    · obtain ⟨t, run, ok⟩ := hb q s (h.2 g)
      exact ⟨_, .right g run, ok⟩
  | loop p i r b hb =>
    simp only [wp] at h
    obtain ⟨init, step, finish⟩ := h
    induction s using (measure r).wf.induction with
    | h x ih =>
      by_cases g : p x
      · obtain ⟨y, run, iy, lt⟩ := hb (fun y => i y ∧ r y < r x) x (step x init g)
        obtain ⟨z, rest, ok⟩ := ih y lt iy
        exact ⟨_, .more g run rest, ok⟩
      · exact ⟨_, .done g, finish x init g⟩

theorem deterministic {c : Cmd S} {s t u} (h : Runs c s t) (other : Runs c s u) :
    t = u := by
  induction h generalizing u <;> cases other <;> grind

theorem allResults {c : Cmd S} {s t} {q : S → Prop} (h : wp c q s)
    (run : Runs c s t) : q t := by
  obtain ⟨u, other, ok⟩ := sound c q s h
  exact deterministic other run ▸ ok

theorem foldInvariant {A : Type} {f : S → A → S} {init : S} {xs : List A}
    (q : S → Prop) (base : q init) (step : ∀ s x, q s → q (f s x)) :
    q (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact base
  | cons x xs ih => exact ih (step _ x base)

#print axioms sound
#print axioms deterministic
#print axioms allResults
#print axioms foldInvariant
end TsCore
