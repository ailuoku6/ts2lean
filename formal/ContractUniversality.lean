import Std
set_option autoImplicit false

/- A constructive simulation of deterministic binary Turing machines.
   Source: an unbounded tape, represented by two finite lists with blank tails.
   Target: a single, finite, pure, tail-recursive bigint helper. No tape,
   table lookup, machine transition or fuel parameter is a target primitive. -/
namespace ts2lean

abbrev Word := List Bool

def bit (b : Bool) : Nat := if b then 1 else 0

def encode : Word → Nat
  | [] => 0
  | b :: bs => bit b + 2 * encode bs

def top (xs : Word) : Bool := xs.headD false

theorem low (xs : Word) : encode xs % 2 = bit (top xs) := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [encode, top, bit] <;> omega

theorem pop (xs : Word) : encode xs / 2 = encode xs.tail := by
  cases xs with
  | nil => rfl
  | cons b bs => cases b <;> simp [encode, bit] <;> omega

-- All natural inputs have finite binary encodings. Trailing blank cells
-- need not have unique list representations.
theorem represent (n : Nat) : ∃ xs, encode xs = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨[], hz.symm⟩
    obtain ⟨xs, h⟩ := ih (n / 2) (by omega)
    by_cases even : n % 2 = 0
    · exact ⟨false :: xs, by simp [encode, bit, h]; omega⟩
    · exact ⟨true :: xs, by simp [encode, bit, h]; omega⟩

namespace TM

inductive Action where
  | halt
  | left (write : Bool) (next : Nat)
  | right (write : Bool) (next : Nat)

-- One action per scanned bit. The initial state is 0. Missing rows halt.
abbrev Row := Action × Action
abbrev Table := List Row

structure Config where
  pc : Nat
  l : Word  -- nearest left neighbour first
  r : Word  -- scanned cell first

def act (s : Config) : Action → Nat ⊕ Config
  | .halt => .inl (encode s.r)
  | .left b q => .inr ⟨q, s.l.tail, top s.l :: b :: s.r.tail⟩
  | .right b q => .inr ⟨q, b :: s.l, s.r.tail⟩

def step (m : Table) (s : Config) : Nat ⊕ Config :=
  match m[s.pc]? with
  | none => act s .halt
  | some row => act s (if top s.r then row.2 else row.1)

end TM

namespace Core

-- Nonnegative bigint fragment. div2 and mod2 are / 2n and % 2n.
structure Args where
  pc : Nat
  l : Nat
  r : Nat

inductive Expr where
  | lit (n : Nat)
  | pc | l | r
  | add (x y : Expr)
  | div2 (x : Expr)
  | mod2 (x : Expr)

def eval (a : Args) : Expr → Nat
  | .lit n => n
  | .pc => a.pc
  | .l => a.l
  | .r => a.r
  | .add x y => eval a x + eval a y
  | .div2 x => eval a x / 2
  | .mod2 x => eval a x % 2

-- Function body: return e, return run(p,l,r), or branch on strict equality.
inductive Body where
  | ret (e : Expr)
  | call (dst lhs rhs : Expr)
  | branch (x y : Expr) (yes no : Body)

def evalBody (a : Args) : Body → Nat ⊕ Args
  | .ret e => .inl (eval a e)
  | .call p lhs rhs => .inr ⟨eval a p, eval a lhs, eval a rhs⟩
  | .branch x y t f => if eval a x = eval a y then evalBody a t else evalBody a f

def step (body : Body) (a : Args) := evalBody a body

end Core

open Core

def pack (s : TM.Config) : Args := ⟨s.pc, encode s.l, encode s.r⟩

def pushBit (b x : Expr) : Expr := .add b (.add x x)

def emitAction : TM.Action → Body
  | .halt => .ret .r
  | .left b q =>
    .call (.lit q) (.div2 .l)
      (pushBit (.mod2 .l) (pushBit (.lit (bit b)) (.div2 .r)))
  | .right b q =>
    .call (.lit q) (pushBit (.lit (bit b)) .l) (.div2 .r)

def emitRow (row : TM.Row) : Body :=
  .branch (.mod2 .r) (.lit 0) (emitAction row.1) (emitAction row.2)

def dispatch (base : Nat) : TM.Table → Body
  | [] => .ret .r
  | row :: rows =>
    .branch .pc (.lit base) (emitRow row) (dispatch (base + 1) rows)

def compile := dispatch 0

def packResult : Nat ⊕ TM.Config → Nat ⊕ Args
  | .inl n => .inl n
  | .inr s => .inr (pack s)

theorem action_ok (s : TM.Config) (op : TM.Action) :
    evalBody (pack s) (emitAction op) = packResult (TM.act s op) := by
  cases op <;> simp [emitAction, evalBody, eval, pack, TM.act, packResult,
    encode, pushBit, low, pop, Nat.two_mul]

theorem row_ok (s : TM.Config) (row : TM.Row) :
    evalBody (pack s) (emitRow row) =
      packResult (TM.act s (if top s.r then row.2 else row.1)) := by
  cases h : top s.r <;>
    simp [emitRow, evalBody, eval, show (pack s).r = encode s.r from rfl,
      low, h, bit, action_ok]

theorem dispatch_ok (s : TM.Config) (m : TM.Table) (base i : Nat)
    (h : s.pc = base + i) :
    evalBody (pack s) (dispatch base m) =
      packResult (match m[i]? with
        | none => TM.act s .halt
        | some row => TM.act s (if top s.r then row.2 else row.1)) := by
  induction m generalizing base i with
  | nil => simp [dispatch, evalBody, eval, pack, TM.act, packResult]
  | cons row rows ih =>
    cases i with
    | zero =>
      simp [dispatch, evalBody, eval, show (pack s).pc = base by simpa [pack] using h, row_ok]
    | succ i =>
      have ne : (pack s).pc ≠ base := by change s.pc ≠ base; omega
      simpa [dispatch, evalBody, eval, ne] using ih (base+1) i (by omega)

theorem step_ok (m : TM.Table) (s : TM.Config) :
    Core.step (compile m) (pack s) = packResult (TM.step m s) := by
  exact dispatch_ok s m 0 s.pc (by omega)

-- Observation at a finite depth, not a bound on legal programs.
-- none means "not yet returned"; even a halting action costs one observation.
def observe {S V : Type} (step : S → V ⊕ S) : Nat → S → Option V
  | 0, _ => none
  | k+1, s => match step s with
    | .inl n => some n
    | .inr t => observe step k t

theorem observe_ok (m : TM.Table) (k : Nat) (s : TM.Config) :
    observe (Core.step (compile m)) k (pack s) = observe (TM.step m) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [observe, observe, step_ok]
    cases h : TM.step m s with
    | inl n => rfl
    | inr t => exact ih t

def Returns {S V : Type} (step : S → V ⊕ S) (s : S) (n : V) : Prop :=
  ∃ k, observe step k s = some n

def Diverges {S V : Type} (step : S → V ⊕ S) (s : S) : Prop :=
  ∀ k, observe step k s = none

-- Total deterministic step functions have no stuck configurations.
theorem diverges_iff {S V : Type} (step : S → V ⊕ S) (s : S) :
    Diverges step s ↔ ¬ ∃ n, Returns step s n := by
  constructor
  · rintro h ⟨n,k,hk⟩
    rw [h k] at hk
    contradiction
  · intro h k
    cases hk : observe step k s with
    | none => rfl
    | some n => exact False.elim (h ⟨n,k,hk⟩)

def TM.start (w : Word) : TM.Config := ⟨0, [], w⟩
def Core.start (n : Nat) : Args := ⟨0, 0, n⟩

theorem returns_iff (m : TM.Table) (w : Word) (out : Nat) :
    Returns (Core.step (compile m)) (Core.start (encode w)) out ↔
      Returns (TM.step m) (TM.start w) out := by
  change Returns _ (pack (TM.start w)) out ↔ _
  simp only [Returns, observe_ok]

theorem diverges_equiv (m : TM.Table) (w : Word) :
    Diverges (Core.step (compile m)) (Core.start (encode w)) ↔
      Diverges (TM.step m) (TM.start w) := by
  simp only [diverges_iff, returns_iff]

-- Small checks of both directions of movement and unbounded divergence.
example : observe (Core.step (compile [(.right true 1, .halt), (.left false 2, .halt)]))
    3 (Core.start 0) = some 1 := by decide

example : Diverges (Core.step (compile [(.right false 0, .right false 0)]))
    (Core.start 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [observe]
    have fixed : Core.step (compile [(.right false 0, .right false 0)])
        (Core.start 0) = .inr (Core.start 0) := by rfl
    rw [fixed]
    exact ih

-- The actual helper semantics uses signed integers. BigInt division truncates
-- toward zero, and remainder has the sign of the dividend.
namespace Big

structure Env where
  pc : Int
  l : Int
  r : Int

def widen (a : Args) : Env := ⟨a.pc, a.l, a.r⟩

def expr (a : Env) : Expr → Int
  | .lit n => n
  | .pc => a.pc
  | .l => a.l
  | .r => a.r
  | .add x y => expr a x + expr a y
  | .div2 x => (expr a x).tdiv 2
  | .mod2 x => (expr a x).tmod 2

def runStep (a : Env) : Body → Int ⊕ Env
  | .ret e => .inl (expr a e)
  | .call p lhs rhs => .inr ⟨expr a p, expr a lhs, expr a rhs⟩
  | .branch x y t f => if expr a x = expr a y then runStep a t else runStep a f

def step (b : Body) (a : Env) := runStep a b
def start (n : Nat) := widen (Core.start n)

theorem expr_ok (a : Args) (e : Expr) : expr (widen a) e = ↑(eval a e) := by
  induction e with
  | add x y ih jh => simp [expr, eval, ih, jh]
  | div2 x ih => rw [expr, ih, eval, Int.ofNat_tdiv]; rfl
  | mod2 x ih => rw [expr, ih, eval, Int.ofNat_tmod]; rfl
  | _ => rfl

def widenStep : Nat ⊕ Args → Int ⊕ Env
  | .inl n => .inl n
  | .inr a => .inr (widen a)

theorem body_ok (a : Args) (b : Body) :
    runStep (widen a) b = widenStep (evalBody a b) := by
  induction b with
  | branch x y t f ih jh =>
    simp only [runStep, expr_ok, Int.ofNat_inj, evalBody, ih, jh]
    split <;> rfl
  | _ => simp only [runStep, expr_ok, evalBody]; rfl

theorem obs_ok (b : Body) (k : Nat) (a : Args) :
    observe (step b) k (widen a) =
      (observe (Core.step b) k a).map Int.ofNat := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [observe, observe, step, body_ok, Core.step]
    cases evalBody a b with
    | inl n => rfl
    | inr t => exact ih t

end Big

theorem bigint_simulation (m : TM.Table) (w : Word) (k : Nat) :
    observe (Big.step (compile m)) k (Big.start (encode w)) =
      (observe (TM.step m) k (TM.start w)).map Int.ofNat := by
  rw [Big.start, Big.obs_ok, ← observe_ok]
  rfl

-- @requires input >= 0n
-- @prove r => r === run(0n, 0n, input)
-- Strict equality forces evaluation of the helper even for negative candidates.
def PostEval (body : Body) (input : Nat) (candidate : Int) (b : Bool) : Prop :=
  ∃ y, Returns (Big.step body) (Big.start input) y ∧
    decide (candidate = y) = b

theorem post_iff (m : TM.Table) (w : Word) (r : Int) (b : Bool) :
    PostEval (compile m) (encode w) r b ↔
      ∃ n, Returns (TM.step m) (TM.start w) n ∧ decide (r = (n : Int)) = b := by
  constructor
  · rintro ⟨y, ⟨k, hk⟩, hb⟩
    rw [bigint_simulation] at hk
    cases he : observe (TM.step m) k (TM.start w) with
    | none => simp [he] at hk
    | some n =>
      simp [he] at hk
      exact ⟨n, ⟨k, he⟩, by simpa [hk]⟩
  · rintro ⟨n, ⟨k, hk⟩, hb⟩
    exact ⟨↑n, ⟨k, by rw [bigint_simulation, hk]; rfl⟩, hb⟩

theorem post_true_iff (m : TM.Table) (w : Word) (r : Nat) :
    PostEval (compile m) (encode w) r true ↔ Returns (TM.step m) (TM.start w) r := by
  simp [post_iff, Int.ofNat_inj]

theorem post_undefined_iff (m : TM.Table) (w : Word) (r : Int) :
    (¬ ∃ b, PostEval (compile m) (encode w) r b) ↔
      Diverges (TM.step m) (TM.start w) := by
  rw [diverges_iff]
  simp only [post_iff]
  constructor
  · rintro h ⟨y,hy⟩
    exact h ⟨_, y, hy, rfl⟩
  · rintro h ⟨_, y, hy, _⟩
    exact h ⟨y,hy⟩

-- A finite helper for every binary TM. The body depends on the table alone.
theorem contract_universal (m : TM.Table) :
    ∃ body : Body, ∀ w : Word,
      (∀ r : Nat, PostEval body (encode w) r true ↔
        Returns (TM.step m) (TM.start w) r) ∧
      (∀ r : Int, (¬ ∃ b, PostEval body (encode w) r b) ↔
        Diverges (TM.step m) (TM.start w)) :=
  ⟨compile m, fun w => ⟨post_true_iff m w, post_undefined_iff m w⟩⟩

-- Natural-number graph formulation. Every input has a finite tape by
-- represent, so this conclusion covers all natural arguments.
def MachineComputes (m : TM.Table) (graph : Nat → Nat → Prop) : Prop :=
  ∀ w y, Returns (TM.step m) (TM.start w) y ↔ graph (encode w) y

theorem every_tm_graph (graph : Nat → Nat → Prop)
    (h : ∃ m, MachineComputes m graph) :
    ∃ body : Body, ∀ x y : Nat, PostEval body x y true ↔ graph x y := by
  obtain ⟨m, hm⟩ := h
  refine ⟨compile m, ?_⟩
  intro x y
  obtain ⟨w, rfl⟩ := represent x
  exact (post_true_iff m w y).trans (hm w y)

#print axioms represent
#print axioms step_ok
#print axioms observe_ok
#print axioms returns_iff
#print axioms diverges_equiv
#print axioms bigint_simulation
#print axioms post_iff
#print axioms contract_universal
#print axioms every_tm_graph

end ts2lean
