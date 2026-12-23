import Std
set_option autoImplicit false

/- A normalized, typed core for pure TS bigint and boolean programs.
   Local variables use Lean binders. Calls bind their arguments, check the
   callee's precondition and then run its body. Division truncates toward
   zero. The source interpreter fails on division by zero or a failed check. -/
namespace TsCert

inductive Op : Type → Type → Type → Type where
  | add : Op Int Int Int
  | sub : Op Int Int Int
  | mul : Op Int Int Int
  | div : Op Int Int Int
  | rem : Op Int Int Int
  | lt : Op Int Int Bool
  | gt : Op Int Int Bool
  | ge : Op Int Int Bool
  | le : Op Int Int Bool
  | eq : Op Int Int Bool
  | iffB : Op Bool Bool Bool

variable {α β γ : Type}

def Op.apply : Op α β γ → α → β → γ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => Int.tdiv
  | .rem => Int.tmod
  | .lt => fun a b => decide (a < b)
  | .gt => fun a b => decide (a > b)
  | .ge => fun a b => decide (a ≥ b)
  | .le => fun a b => decide (a ≤ b)
  | .eq => fun a b => decide (a = b)
  | .iffB => fun a b => decide (a = b)

def Op.ready : Op α β γ → β → Bool
  | .div | .rem => fun b => decide (b ≠ 0)
  | _ => fun _ => true

inductive Expr : Type → Type 1 where
  | val {α : Type} (x : α) : Expr α
  | bin {α β γ : Type} (op : Op α β γ) (a : Expr α) (b : Expr β) : Expr γ
  | bind {α β : Type} (a : Expr α) (body : α → Expr β) : Expr β
  | branch {α : Type} (test : Expr Bool) (yes no : Expr α) : Expr α
  | check {α : Type} (test : Bool) (body : Expr α) : Expr α

def run {α : Type} (e : Expr α) : Option α := match e with
  | .val x => some x
  | .bin op a b => do
    let x ← run a
    let y ← run b
    if op.ready y then some (op.apply x y) else none
  | .bind a body => (run a).bind (fun x => run (body x))
  | .branch p t f => (run p).bind (fun x => if x then run t else run f)
  | .check p body => if p then run body else none

-- Compilation separates a total expression from its path-sensitive domain.
def value {α : Type} (e : Expr α) : α := match e with
  | .val x => x
  | .bin op a b => op.apply (value a) (value b)
  | .bind a body => value (body (value a))
  | .branch p t f => if value p then value t else value f
  | .check _ body => value body

def safe {α : Type} (e : Expr α) : Prop := match e with
  | .val _ => True
  | .bin op a b => safe a ∧ safe b ∧ op.ready (value b) = true
  | .bind a body => safe a ∧ safe (body (value a))
  | .branch p t f => safe p ∧ (if value p then safe t else safe f)
  | .check p body => p = true ∧ safe body

theorem compile_correct (e : Expr α) (x : α) :
    run e = some x ↔ safe e ∧ value e = x := by
  induction e with
  | val => simp [run, safe, value]
  | bin op a b ha hb =>
    simp [run, safe, value, Option.bind_eq_some_iff, ha, hb]
    grind
  | bind a body ha h =>
    simp [run, safe, value, Option.bind_eq_some_iff, ha, h, and_assoc]
  | branch p t f hp ht hf =>
    simp [run, safe, value, Option.bind_eq_some_iff, hp]
    cases h : value p <;> simp [ht, hf, and_assoc]
  | check p body ih =>
    cases p <;> simp [run, safe, value, ih]

theorem link (e : Expr α) (x : α) (hs : safe e) (hv : value e = x) :
    run e = some x := (compile_correct e x).mpr ⟨hs, hv⟩

-- The contract talks about execution, including the actual returned value.
def Satisfies (pre : Expr Bool) (body : Expr α) (post : α → Expr Bool) : Prop :=
  run pre = some true → ∃ x, run body = some x ∧ run (post x) = some true

theorem sound {pre : Expr Bool} {body : Expr α} {post : α → Expr Bool}
    {p : Bool} {f : α} {q : Bool}
    (hp : run pre = some p)
    (hc : p = true → run body = some f)
    (hq : p = true → run (post f) = some q)
    (proof : p = true → q = true) : Satisfies pre body post := by
  intro h
  have ok := Option.some.inj (hp.symm.trans h)
  exact ⟨f, hc ok, (hq ok).trans (congrArg some (proof ok))⟩

theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

#print axioms square_nonneg
#print axioms compile_correct
#print axioms link
#print axioms sound
end TsCert
