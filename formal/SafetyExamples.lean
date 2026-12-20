import Std
set_option autoImplicit false

/- Hand-written models for docs/safety-memory.md. No TS frontend is assumed. -/
namespace ts2lean.Safety

inductive Input where
  | null | undef | user (id : Int)

-- none is a nullish receiver fault, not a JS undefined result.
def readId : Input → Option Int
  | .user id => some id
  | .null | .undef => none

def guarded : Input → Option Int
  | .null | .undef => some 0
  | u@(.user _) => readId u

theorem guardedSafe (u : Input) : ∃ id, guarded u = some id := by
  cases u <;> simp [guarded, readId]

theorem assertedFaults (u : Input) :
    readId u = none ↔ u = .null ∨ u = .undef := by
  cases u <;> simp [readId]

-- A single owner acquires a fresh subscription. Cleanup succeeds synchronously.
inductive Exit where
  | returned | threw
  deriving DecidableEq

structure State where
  live : List Nat
  exit : Exit

def finallyOff (h : Nat) (s : State) : State :=
  {s with live := s.live.erase h}

theorem restoresOnBothExits (before : List Nat) (h : Nat) (e : Exit)
    (fresh : h ∉ before) :
    let after := finallyOff h ⟨h :: before, e⟩
    after.live = before ∧ h ∉ after.live ∧ after.exit = e := by
  simp [finallyOff, fresh]

theorem missedOnThrow (before : List Nat) (h : Nat) (fresh : h ∉ before) :
    let s : State := ⟨h :: before, .threw⟩
    let after := if s.exit = .returned then finallyOff h s else s
    h ∈ after.live ∧ after.live ≠ before := by
  simp [fresh]

-- A long-lived event bus retains a closure which captures a page.
-- A second root (cache) may independently retain the same page.
inductive Node where
  | bus | callback | page | cache
  deriving DecidableEq

inductive Reach (subscribed cached : Bool) : Node → Prop where
  | bus : Reach subscribed cached .bus
  | cache : Reach subscribed cached .cache
  | listener : Reach subscribed cached .bus → subscribed = true →
      Reach subscribed cached .callback
  | captured : Reach subscribed cached .callback → Reach subscribed cached .page
  | entry : Reach subscribed cached .cache → cached = true → Reach subscribed cached .page

theorem pageRetained (subscribed cached : Bool) :
    Reach subscribed cached .page ↔ subscribed = true ∨ cached = true := by
  constructor
  · intro h
    cases h with
    | captured cb => cases cb with
      | listener _ onBus => exact .inl onBus
    | entry _ inCache => exact .inr inCache
  · rintro (onBus | inCache)
    · exact .captured (.listener .bus onBus)
    · exact .entry .cache inCache

#print axioms guardedSafe
#print axioms assertedFaults
#print axioms restoresOnBothExits
#print axioms missedOnThrow
#print axioms pageRetained
end ts2lean.Safety
