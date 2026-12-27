import Std
set_option autoImplicit false

/- Design model for defineRules. Atoms denote *checked* Boolean computations.
   Quantifier binders are mathematical families, not a TS parser or an executable
   enumeration procedure. None includes a failed check and is never false. -/
namespace RuleKernel
universe u
variable {A : Type u}

inductive Rule (A : Type u) : Type (max 1 u) where
  | test (a : A)
  | both (p q : Rule A)
  | either (p q : Rule A)
  | guarded (a : A) (p : Rule A)
  | every {X : Type} (p : X → Rule A)
  | witness {X : Type} (p : X → Rule A)

-- Logical combinations of successful claims, not JS Boolean operators.
def Holds (eval : A → Option Bool) : Rule A → Prop
  | .test a => eval a = some true
  | .both p q => Holds eval p ∧ Holds eval q
  | .either p q => Holds eval p ∨ Holds eval q
  | .guarded a p => ∃ b, eval a = some b ∧ (b = true → Holds eval p)
  | .every p => ∀ x, Holds eval (p x)
  | .witness p => ∃ x, Holds eval (p x)

-- Backend separates validity conditions from the totalized value.
structure Backend (A : Type u) where
  definedAt : A → Prop
  value : A → Bool

def VC (b : Backend A) : Rule A → Prop
  | .test a => b.definedAt a ∧ b.value a = true
  | .both p q => VC b p ∧ VC b q
  | .either p q => VC b p ∨ VC b q
  | .guarded a p => b.definedAt a ∧ (b.value a = true → VC b p)
  | .every p => ∀ x, VC b (p x)
  | .witness p => ∃ x, VC b (p x)

def Faithful (eval : A → Option Bool) (b : Backend A) : Prop :=
  ∀ a v, eval a = some v ↔ b.definedAt a ∧ b.value a = v

theorem vc_correct {eval : A → Option Bool} {b : Backend A}
    (link : Faithful eval b) (r : Rule A) : VC b r ↔ Holds eval r := by
  induction r with
  | test a => exact (link a true).symm
  | both p q hp hq => simp only [VC, Holds, hp, hq]
  | either p q hp hq => simp only [VC, Holds, hp, hq]
  | guarded a p hp =>
    simp only [VC, Holds, hp, show ∀ v, eval a = some v ↔ _ from link a]
    constructor
    · exact fun ⟨hd, h⟩ => ⟨_, ⟨hd, rfl⟩, h⟩
    · rintro ⟨v, ⟨hd, rfl⟩, h⟩
      exact ⟨hd, h⟩
  | every p ih => simp only [VC, Holds, ih]
  | witness p ih => simp only [VC, Holds, ih]

-- Flatten conjunctions only. Never split existential witnesses or disjunctions.
def splitGoals : Rule A → List (Rule A)
  | .both p q => splitGoals p ++ splitGoals q
  | r => [r]

theorem batch_correct {eval : A → Option Bool} {b : Backend A}
    (link : Faithful eval b) (r : Rule A) :
    (∀ g ∈ splitGoals r, VC b g) ↔ Holds eval r := by
  induction r with
  | both p q hp hq =>
    simp only [splitGoals, List.forall_mem_append, hp, hq, Holds]
  | _ => simp only [splitGoals, List.mem_singleton, forall_eq, vc_correct link]

-- Scope must be feasible and guards must be defined even outside it.
def contract {X : Type} (pre : X → A) (post : X → Rule A) : Rule A :=
  .both (.witness fun x => .test (pre x)) (.every fun x => .guarded (pre x) (post x))

theorem contract_correct {X : Type} (eval : A → Option Bool)
    (pre : X → A) (post : X → Rule A) :
    Holds eval (contract pre post) ↔
    (∃ x, eval (pre x) = some true) ∧
    (∀ x, ∃ b, eval (pre x) = some b) ∧
    (∀ x, eval (pre x) = some true → Holds eval (post x)) := by
  simp only [contract, Holds]
  constructor
  · rintro ⟨feasible, h⟩
    refine ⟨feasible, fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨v,hv,_⟩ := h x
      exact ⟨v,hv⟩
    · obtain ⟨v,hv,hp⟩ := h x
      exact hp (Option.some.inj (hv.symm.trans hx))
  · rintro ⟨feasible, total, postok⟩
    refine ⟨feasible, fun x => ?_⟩
    obtain ⟨v,hv⟩ := total x
    exact ⟨v,hv,fun h => postok x (h ▸ hv)⟩

variable {S T E : Type}

-- A per-step simulation obligation allows different representations.
theorem simulation (src : S → E → S) (dst : T → E → T) (R : S → T → Prop)
    (step : ∀ s t e, R s t → R (src s e) (dst t e))
    (s : S) (t : T) (init : R s t) (es : List E) :
    R (es.foldl src s) (es.foldl dst t) := by
  induction es generalizing s t with
  | nil => exact init
  | cons e es ih => exact ih _ _ (step s t e init)

-- A submitted step table is checked against the reference on related states.
theorem history (src : S → E → S) (dst : T → E → T) (R : S → T → Prop)
    (inv : T → Prop) (goal : S → Prop)
    (step : ∀ s t e, R s t → R (src s e) (dst t e))
    (keep : ∀ t e, inv t → inv (dst t e))
    (reflectGoal : ∀ s t, R s t → inv t → goal s)
    (s : S) (t : T) (init : R s t) (start : inv t) (es : List E) :
    goal (es.foldl src s) := by
  apply reflectGoal _ _ (simulation src dst R step s t init es)
  clear init
  induction es generalizing t with
  | nil => exact start
  | cons e es ih => exact ih _ (keep t e start)

-- Exact boundary for deciding a source property using only its projection.
theorem factors_iff (project : S → T) (p : S → Prop) :
    (∃ q : T → Prop, ∀ s, q (project s) ↔ p s) ↔
    ∀ s t, project s = project t → (p s ↔ p t) := by
  constructor
  · rintro ⟨q,h⟩ s t e
    rw [← h s, ← h t, e]
  · intro h
    refine ⟨fun t => ∃ s, project s = t ∧ p s, fun s => ⟨?_, fun hs => ⟨s,rfl,hs⟩⟩⟩
    rintro ⟨t,e,ht⟩
    exact (h t s e).mp ht

theorem lost_handle :
    ¬ ∃ q : Nat → Prop, ∀ pair : Nat × Nat, q pair.1 ↔ pair.1 = pair.2 := by
  rintro ⟨q,h⟩
  have good : q 0 := (h (0,0)).mpr rfl
  exact Nat.zero_ne_one ((h (0,1)).mp good)

theorem bounded_miss (limit : Nat) :
    ∃ p : Nat → Prop, (∀ n ≤ limit, p n) ∧ ¬ (∀ n, p n) := by
  exact ⟨fun n => n ≤ limit, fun _ h => h, fun h => Nat.not_succ_le_self _ (h (limit+1))⟩

theorem no_split_witness :
    (∃ n : Nat, n = 0) ∧ (∃ n : Nat, n = 1) ∧ ¬ ∃ n : Nat, n = 0 ∧ n = 1 := by
  exact ⟨⟨0,rfl⟩,⟨1,rfl⟩,fun ⟨_,h,k⟩ => Nat.zero_ne_one (h.symm.trans k)⟩

-- Conditional diagonal argument. Expressibility of the negated checker
-- is an explicit hypothesis, not a claim about a particular TS frontend.
theorem diagonal (halts : Nat → Nat → Prop) (check : Nat → Bool)
    (diagonalProgram : ∃ i, ∀ x, halts i x ↔ check x = false) :
    ¬ (∀ i, check i = true ↔ halts i i) := by
  obtain ⟨i,h⟩ := diagonalProgram
  intro correct
  have bad := (correct i).trans (h i)
  cases c : check i <;> simp [c] at bad

#print axioms vc_correct
#print axioms batch_correct
#print axioms contract_correct
#print axioms simulation
#print axioms history
#print axioms factors_iff
#print axioms lost_handle
#print axioms bounded_miss
#print axioms no_split_witness
#print axioms diagonal
end RuleKernel

namespace RuleKernel
-- The required catalogue is independent of the implementation under test.
-- Each old goal may be discharged by a group of new ones, at the SAME input.
theorem migration {K J X : Type} (required : List K) (checked : List J)
    (uses : K → List J) (oldPre oldPost : K → X → Prop)
    (newPre newPost : J → X → Prop)
    (covers : ∀ k ∈ required, uses k ≠ [] ∧ ∀ j ∈ uses k, j ∈ checked)
    (domain : ∀ k ∈ required, ∀ x, oldPre k x → ∀ j ∈ uses k, newPre j x)
    (strength : ∀ k ∈ required, ∀ x, oldPre k x → (∀ j ∈ uses k, newPost j x) → oldPost k x)
    (ok : ∀ j ∈ checked, ∀ x, newPre j x → newPost j x) :
    ∀ k ∈ required, ∀ x, oldPre k x → oldPost k x := by
  intro k hk x hx
  apply strength k hk x hx
  intro j hj
  exact ok j ((covers k hk).2 j hj) x (domain k hk x hx j hj)

-- Equal counts and success of all submitted rules do not imply coverage.
theorem count_is_not_coverage :
    ∃ old fresh : List Nat, old.Nodup ∧ fresh.Nodup ∧ old.length = fresh.length ∧
      (∀ j ∈ fresh, j ≠ 1) ∧ ¬ (∀ k ∈ old, k ≠ 1) := by
  exact ⟨[0,1], [0,2], by decide⟩

#print axioms migration
#print axioms count_is_not_coverage
end RuleKernel

namespace RuleKernel
universe u v
variable {A : Type u} {B : Type v}

def lower (f : A → B) : Rule A → Rule B
  | .test a => .test (f a)
  | .both p q => .both (lower f p) (lower f q)
  | .either p q => .either (lower f p) (lower f q)
  | .guarded a p => .guarded (f a) (lower f p)
  | .every p => .every fun x => lower f (p x)
  | .witness p => .witness fun x => lower f (p x)

-- Matching and completeness precede this theorem. A is the accepted source
-- fragment only. Equality includes the absence of a Boolean result.
theorem lower_correct (src : A → Option Bool) (dst : B → Option Bool)
    (f : A → B) (localProof : ∀ a, dst (f a) = src a) (r : Rule A) :
    Holds dst (lower f r) ↔ Holds src r := by
  induction r with
  | test a => simp only [lower,Holds,localProof]
  | both p q hp hq => simp only [lower,Holds,hp,hq]
  | either p q hp hq => simp only [lower,Holds,hp,hq]
  | guarded a p hp => simp only [lower,Holds,localProof,hp]
  | every p ih => simp only [lower,Holds,ih]
  | witness p ih => simp only [lower,Holds,ih]

theorem pipeline (src : A → Option Bool) (dst : B → Option Bool)
    (f : A → B) (localProof : ∀ a, dst (f a) = src a)
    (b : Backend B) (link : Faithful dst b) (r : Rule A) :
    (∀ g ∈ splitGoals (lower f r), VC b g) ↔ Holds src r :=
  (batch_correct link _).trans (lower_correct src dst f localProof r)

-- Safety can hold on all reachable states without being one-step inductive.
theorem needs_strengthening :
    ∃ (step : Nat → Unit → Nat) (p : Nat → Prop),
      (∀ es : List Unit, p (es.foldl step 0)) ∧
      ¬ (∀ s e, p s → p (step s e)) := by
  let step := fun (s : Nat) (_ : Unit) => if s = 0 then 0 else 2
  refine ⟨step, fun n => n ≤ 1, ?_, ?_⟩
  · intro es
    induction es with
    | nil => exact Nat.zero_le _
    | cons _ _ ih => exact ih
  · intro h
    exact (by decide : ¬ 2 ≤ 1) (h 1 () (by decide))

#print axioms lower_correct
#print axioms pipeline
#print axioms needs_strengthening
end RuleKernel

namespace RuleKernel
-- Requiring exact classification for *every* source predicate forces a
-- lossless projection. Restricted property families may need much less.
theorem all_predicates_iff_injective {S T : Type} (project : S → T) :
    (∀ p : S → Prop, ∃ q : T → Prop, ∀ s, q (project s) ↔ p s) ↔
    (∀ s t, project s = project t → s = t) := by
  constructor
  · intro all s t e
    exact ((factors_iff project (fun x => s = x)).mp (all _) s t e).mp rfl
  · intro inj p
    apply (factors_iff project p).mpr
    intro s t e
    rw [inj s t e]

#print axioms all_predicates_iff_injective
end RuleKernel
