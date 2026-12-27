import Std
set_option autoImplicit false

-- Each descriptor is an interned operation, including constants and binders.
-- The caller chooses the interpretation (syntax, suspended computation, etc.).
namespace Lowering

inductive Forest where
  | nil
  | node (op : Nat) (children rest : Forest)

abbrev Code := List (Nat × Nat)
variable {α : Type}

def width : Forest → Nat
  | .nil => 0
  | .node _ _ rest => width rest + 1

def eval (sem : Nat → List α → α) : Forest → List α
  | .nil => []
  | .node op children rest => sem op (eval sem children) :: eval sem rest

def lower : Forest → Code → Code
  | .nil, k => k
  | .node op children rest, k =>
    lower children ((op, width children) :: lower rest k)

def run (sem : Nat → List α → α) : Code → List α → Option (List α)
  | [], stack => some stack
  | (op,n)::k, stack =>
    if n ≤ stack.length then
      run sem k (sem op (stack.take n).reverse :: stack.drop n)
    else none

theorem length_eval (sem : Nat → List α → α) (t : Forest) :
    (eval sem t).length = width t := by
  induction t <;> simp_all [eval,width]

theorem simulation (sem : Nat → List α → α) (t : Forest) (k : Code) (stack : List α) :
    run sem (lower t k) stack = run sem k ((eval sem t).reverse ++ stack) := by
  induction t generalizing k stack with
  | nil => simp [lower,eval]
  | node op children rest ih ir =>
    rw [lower,ih,run,← length_eval sem children]
    simp [eval,ir]

theorem preserves (sem : Nat → List α → α) (t : Forest) (out : Code)
    (h : lower t [] = out) (k : Code) (stack : List α) :
    run sem (out ++ k) stack = run sem k ((eval sem t).reverse ++ stack) := by
  have append (u : Forest) (a b : Code) : lower u a ++ b = lower u (a ++ b) := by
    induction u generalizing a with
    | nil => rfl
    | node op children rest ih ir => simp [lower,ih,ir]
  rw [← h,append]
  exact simulation _ _ _ _
end Lowering
