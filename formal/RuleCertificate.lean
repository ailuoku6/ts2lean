-- Embedded after Certificate and RuleKernel in a fresh per-target namespace.
namespace RuleCert
open TsCert RuleKernel
variable {α : Type}

-- A predicate observes the actual returned value. An execution failure is
-- distinct from both successful Boolean values, including in a guard.
def observe (body : Expr α) (p : α → Expr Bool) : Option Bool :=
  (run body).bind (fun y => run (p y))

def backend : Backend (Expr Bool) := ⟨safe, value⟩

theorem link_result (body : Expr α) (y : α) (h : run body = some y)
    (r : Rule (α → Expr Bool)) :
    VC backend (lower (fun p => p y) r) ↔ Holds (observe body) r := by
  have link : Faithful (run (α := Bool)) backend := fun a v => compile_correct a v
  have localProof : ∀ p : α → Expr Bool, run (p y) = observe body p := by
    intro p
    simp [observe, h]
  exact (vc_correct link _).trans ((batch_correct link _).symm.trans
    (pipeline (observe body) run (fun p => p y) localProof backend link r))

def Checked (pre : Expr Bool) (body : Expr α) (r : Rule (α → Expr Bool)) : Prop :=
  run pre = some true → (∃ y, run body = some y) ∧ Holds (observe body) r

theorem checked {pre : Expr Bool} {body : Expr α} {r : Rule (α → Expr Bool)}
    {p : Bool} {y : α} (hp : run pre = some p)
    (ht : p = true → run body = some y)
    (hv : p = true → VC backend (lower (fun f => f y) r)) : Checked pre body r := by
  intro h
  have ok := Option.some.inj (hp.symm.trans h)
  exact ⟨⟨y, ht ok⟩, (link_result body y (ht ok) r).mp (hv ok)⟩

#print axioms link_result
#print axioms checked
end RuleCert
