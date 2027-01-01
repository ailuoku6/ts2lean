-- Adapted from AnseronUI Resources.lean and Ownership.lean (MIT). See THIRD_PARTY_NOTICES.txt.
import Std

namespace Resources

-- Each handle denotes one acquisition site within a single owner activation.
inductive Event where
  | acquire (id : Nat)
  | release (id : Nat)
  | use (id : Nat)
  | escape (id : Nat)

abbrev Trace := List Event

def step (live : List Nat) : Event → Option (List Nat)
  | .acquire i => if i ∈ live then none else some (i :: live)
  | .release i => if i ∈ live then some (live.erase i) else none
  | .use i => if i ∈ live then some live else none
  | .escape _ => none

def run (live : List Nat) : Trace → Option (List Nat)
  | [] => some live
  | e :: es => (step live e).bind (fun next => run next es)

theorem compose (a b : Trace) (live : List Nat) :
    run live (a ++ b) = (run live a).bind (fun next => run next b) := by
  induction a generalizing live with
  | nil => rfl
  | cons e es ih => cases h : step live e <;> simp [run, h, ih]

theorem doubleRelease (live : List Nat) (i : Nat) (h : live.Nodup) :
    run live [.release i, .release i] = none := by
  have absent := List.Nodup.not_mem_erase (a := i) h
  by_cases m : i ∈ live <;> simp [run, step, m, absent]

theorem afterRelease (live : List Nat) (i : Nat) (h : live.Nodup) :
    run live [.release i, .use i] = none := by
  have absent := List.Nodup.not_mem_erase (a := i) h
  by_cases m : i ∈ live <;> simp [run, step, m, absent]

theorem noEscape (live : List Nat) (before rest : Trace) (i : Nat) :
    run live (before ++ .escape i :: rest) = none := by
  rw [compose]
  cases run live before <;> rfl

theorem wrongHandle (i j : Nat) (different : i ≠ j) :
    run [] [.acquire i, .release j] = none := by
  simp [run, step, Ne.symm different]

def check (paths : List Trace) : Bool :=
  paths.all fun path => run [] path == some []

-- An arbitrary finite sequence of rerenders may take different branches.
def Safe (paths : List Trace) : Prop :=
  ∀ history : List Trace, (∀ path ∈ history, path ∈ paths) → run [] history.flatten = some []

theorem certify (paths : List Trace) (valid : check paths = true) : Safe paths := by
  intro history
  induction history with
  | nil => intro; rfl
  | cons path tail ih =>
    intro included
    have ok : run [] path = some [] :=
      eq_of_beq ((List.all_eq_true.mp valid) path (included path (by simp)))
    rw [List.flatten_cons, compose, ok]
    exact ih (fun p hp => included p (by simp [hp]))

theorem everyExit (paths : List Trace) (safe : Safe paths) (path : Trace) (h : path ∈ paths) :
    run [] path = some [] := by
  simpa using safe [path] (by simpa using h)

-- A rejected owner must include the exact failing path in its certificate.
def Violates (paths : List Trace) (index : Nat) : Prop :=
  ¬ Safe paths ∧ ∃ path, paths[index]? = some path ∧ run [] path ≠ some []

theorem reject (paths : List Trace) (index : Nat)
    (bad : (paths[index]?.bind (run []) != some []) = true)
    (existsPath : index < paths.length) : Violates paths index := by
  let path := paths[index]
  have found : paths[index]? = some path := List.getElem?_eq_getElem existsPath
  have invalid : run [] path ≠ some [] := by
    intro ok
    simp [found, ok] at bad
  exact ⟨fun safe => invalid (everyExit paths safe path (List.getElem_mem existsPath)),
    path, found, invalid⟩

end Resources

namespace Ownership
open Resources

-- The source fragment uses lexical declaration IDs. A handle can be copied
-- into arbitrarily many immutable bindings, but disposing any alias consumes it.
inductive Source where
  | bind (slot site : Nat)
  | alias (slot fromSlot : Nat)
  | read (slot : Nat)
  | dispose (slot : Nat)
  | exportRef (slot : Nat)

abbrev Env := Nat → Nat
def update (env : Env) (slot site : Nat) : Env := fun x => if x = slot then site else env x

def eval (env : Env) (live : List Nat) : List Source → Option (List Nat)
  | [] => some live
  | .bind x i :: t => if i ∈ live then none else eval (update env x i) (i :: live) t
  | .alias x y :: t => if env y ∈ live then eval (update env x (env y)) live t else none
  | .read x :: t => if env x ∈ live then eval env live t else none
  | .dispose x :: t => if env x ∈ live then eval env (live.erase (env x)) t else none
  | .exportRef _ :: _ => none

def lower (env : Env) : List Source → Trace
  | [] => []
  | .bind x i :: t => .acquire i :: lower (update env x i) t
  | .alias x y :: t => .use (env y) :: lower (update env x (env y)) t
  | .read x :: t => .use (env x) :: lower env t
  | .dispose x :: t => .release (env x) :: lower env t
  | .exportRef x :: t => .escape (env x) :: lower env t

theorem preserves (env : Env) (live : List Nat) (src : List Source) :
    run live (lower env src) = eval env live src := by
  induction src generalizing env live with
  | nil => rfl
  | cons op tail ih =>
    cases op <;> simp only [lower, eval, run, Resources.step] <;> first | rfl | split <;> simp [ih]

def Matches (program : List (List Source)) (paths : List Trace) : Prop :=
  ∀ live, paths.map (run live) = program.map (eval (fun _ => 0) live)

theorem translation (program : List (List Source)) (paths : List Trace)
    (same : program.map (lower (fun _ => 0)) = paths) : Matches program paths := by
  subst paths
  intro live
  simp [List.map_map, Function.comp_def, preserves]

-- A slot holds at most one current handle. A collection holds arbitrary
-- distinct handles. A callback can fire, resume after teardown or be cancelled.
inductive Action where
  | put | drop | insert | fire | drain | guarded | resume | overwrite
deriving DecidableEq

def next (n : Nat) : Action → Option Nat
  | .put => if n = 0 then some 1 else none
  | .drop | .drain => some 0
  | .insert | .guarded => some (n+1)
  | .fire => if n = 1 then some 0 else none
  | .resume | .overwrite => none

def execute (n : Nat) : List Action → Option Nat
  | [] => some n
  | op :: more => (next n op).bind (fun m => execute m more)

-- Prove one invariant for all callback orders and any finite number of ticks.
def History (ops : List (List Action)) (n : Nat) : List (List Action) → Option Nat
  | [] => some n
  | word :: tail => if word ∈ ops then (execute n word).bind (fun m => History ops m tail) else none

theorem inductionRule (ops : List (List Action)) (P : Nat → Prop)
    (closed : ∀ word ∈ ops, ∀ n, P n → ∃ m, execute n word = some m ∧ P m)
    (n : Nat) (start : P n) (history : List (List Action)) (valid : ∀ w ∈ history, w ∈ ops) :
    ∃ m, History ops n history = some m ∧ P m := by
  induction history generalizing n with
  | nil => exact ⟨n, rfl, start⟩
  | cons w ws ih =>
    have hw := valid w (by simp)
    obtain ⟨m, hm, inv⟩ := closed w hw n start
    simpa [History, hw, hm] using ih m inv (fun a ha => valid a (by simp [ha]))

def Clean (ops : List (List Action)) (stop : List Action) (start : Nat) : Prop :=
  ∀ h, (∀ w ∈ h, w ∈ ops) → (History ops start h).bind (fun m => execute m stop) = some 0

theorem cleanWith (ops : List (List Action)) (stop : List Action) (start : Nat) (P : Nat → Prop)
    (initial : P start)
    (closed : ∀ w ∈ ops, ∀ n, P n → ∃ m, execute n w = some m ∧ P m)
    (cleanup : ∀ n, P n → execute n stop = some 0) : Clean ops stop start := by
  intro h valid
  obtain ⟨m, hm, inv⟩ := inductionRule ops P closed start initial h valid
  rw [hm]
  exact cleanup m inv

theorem slot (ops : List (List Action)) (stop : List Action)
    (valid : ∀ w ∈ ops, execute 0 w ∈ [some 0, some 1] ∧ execute 1 w ∈ [some 0, some 1])
    (ends : execute 0 stop = some 0 ∧ execute 1 stop = some 0) : Clean ops stop 0 := by
  apply cleanWith ops stop 0 (fun n => n = 0 ∨ n = 1) (Or.inl rfl)
  · intro w hw n hn
    have hv : execute n w = some 0 ∨ execute n w = some 1 := by
      rcases hn with rfl | rfl
      · simpa using (valid w hw).1
      · simpa using (valid w hw).2
    rcases hv with h | h
    · exact ⟨0,h,Or.inl rfl⟩
    · exact ⟨1,h,Or.inr rfl⟩
  · intro n hn
    rcases hn with rfl | rfl
    · exact ends.1
    · exact ends.2

theorem recurring (stop : List Action) (ends : execute 1 stop = some 0) :
    Clean [[.fire,.put]] stop 1 := by
  apply cleanWith _ _ 1 (fun n => n = 1) rfl
  · intro w hw n hn
    simp at hw
    subst w
    exact ⟨1, by rw [show n = 1 from hn]; rfl, rfl⟩
  · intro n hn
    rwa [show n = 1 from hn]

theorem collection (ops : List (List Action)) (stop : List Action)
    (valid : ∀ w ∈ ops, w = [.insert] ∨ w = [.guarded] ∨ w = [.drain])
    (ends : stop = [.drain]) : Clean ops stop 0 := by
  apply cleanWith _ _ 0 (fun _ => True) trivial
  · intro w hw n _
    rcases valid w hw with rfl | rfl | rfl <;> exact ⟨_, rfl, trivial⟩
  · intro n _
    subst stop
    rfl

-- Draining consumes each distinct disposer, independent of collection size.
theorem releaseAll (ids : List Nat) :
    run ids (ids.map Resources.Event.release) = some [] := by
  induction ids with
  | nil => rfl
  | cons a ids ih => simp [run, Resources.step, ih]

def cacheStep (cap : Nat) (guarded : Bool) (n : Nat) : Nat :=
  if guarded && n >= cap then n else n+1

def sizeAfter (cap : Nat) (guarded : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => cacheStep cap guarded (sizeAfter cap guarded k)

theorem bounded (cap : Nat) (guarded : Bool) (check : guarded = true) (k : Nat) :
    sizeAfter cap guarded k ≤ cap := by
  subst guarded
  induction k with
  | zero => simp [sizeAfter]
  | succ k ih => simp [sizeAfter, cacheStep]; split <;> omega

theorem unbounded (cap k : Nat) : sizeAfter cap false k = k := by
  induction k <;> simp_all [sizeAfter, cacheStep]

-- Outgoing edges of a closed cut stay within it, including cycles.
abbrev Edge := Nat × Nat
inductive Reach (edges : List Edge) (root : Nat) : Nat → Prop where
  | start : Reach edges root root
  | hop {a b} : Reach edges root a → (a,b) ∈ edges → Reach edges root b

theorem separated (edges : List Edge) (cut : List Nat) (target : Nat)
    (root : 0 ∈ cut) (closed : ∀ e ∈ edges, e.1 ∈ cut → e.2 ∈ cut)
    (outside : target ∉ cut) : ¬ Reach edges 0 target := by
  intro reached
  apply outside
  clear outside
  induction reached with
  | start => exact root
  | hop _ edge ih => exact closed _ edge ih

-- Delivery races are modeled at suspension boundaries. After cancellation
-- a resumed callback must check the owner before registering work.
def resumed (alive guard : Bool) : Option Nat :=
  if alive then some 1 else if guard then some 0 else none

theorem fenced (guard : Bool) : resumed false guard = some 0 ↔ guard = true := by
  cases guard <;> decide

-- One token is moved between the factory and consumer. Transfers conserve
-- the live count and change the only authorized disposer.
inductive Transfer where
  | move (fromOwner toOwner : Nat)
  | close (owner : Nat)

def ownerAfter (owner : Option Nat) : List Transfer → Option (Option Nat)
  | [] => some owner
  | .move a b :: rest => if owner = some a then ownerAfter (some b) rest else none
  | .close a :: rest => if owner = some a then ownerAfter none rest else none

theorem delivered (a b : Nat) : ownerAfter (some a) [.move a b] = some (some b) := by
  simp [ownerAfter]

def handoff (owner : Option Nat) : List Transfer → Bool
  | [] => owner.isNone
  | .move a b :: rest => decide (owner = some a) && handoff (some b) rest
  | .close a :: rest => decide (owner = some a) && handoff none rest

theorem soleOwner (a b c : Nat) :
    handoff (some a) [.move a b, .close c] = true ↔ b = c := by
  simp [handoff]

theorem transferred (a b : Nat) :
    handoff (some a) [.move a b] = false ∧ handoff (some a) [.move a b,.close b] = true := by
  simp [handoff]

-- A service takes the token, then passes it to its final disposer.
theorem throughService (caller service consumer : Nat) :
    handoff (some caller) [.move caller service, .move service consumer, .close consumer] = true := by
  simp [handoff]

-- A successful native registration carries one cancellation obligation.
-- Completion or cancellation atomically takes it. Later deliveries are stale.
inductive Signal where
  | complete | cancel | destroy

def releases : Bool → List Signal → Nat
  | _, [] => 0
  | pending, _ :: tail => (if pending then 1 else 0) + releases false tail

theorem stale (signals : List Signal) : releases false signals = 0 := by
  induction signals <;> simp_all [releases]

theorem exactlyOnce (first : Signal) (tail : List Signal) :
    releases true (first :: tail) = 1 := by simp [releases, stale]

-- Every registered request has a completion, cancellation and teardown path.
-- The source adapter supplies which terminal paths retire the registration.
structure Policy where
  completion : Bool
  cancellation : Bool
  shutdown : Bool

def retires (p : Policy) : Signal → Bool
  | .complete => p.completion
  | .cancel => p.cancellation
  | .destroy => p.shutdown

def deliveredCount (p : Policy) (pending : Bool) : List Signal → Nat
  | [] => 0
  | s :: rest =>
    let take := pending && retires p s
    (if take then 1 else 0) + deliveredCount p (pending && !take) rest

theorem retirement (p : Policy) (ok : p.completion && p.cancellation && p.shutdown = true)
    (first : Signal) (tail : List Signal) : deliveredCount p true (first :: tail) = 1 := by
  have late (xs : List Signal) : deliveredCount p false xs = 0 := by
    induction xs <;> simp_all [deliveredCount]
  simp at ok
  cases first <;> simp [deliveredCount, retires, ok, late]

theorem missingCancel : deliveredCount ⟨true,false,true⟩ true [.cancel] = 0 := by decide

end Ownership

namespace Worklist
open Ownership

-- A producer supplies the order in which it removed vertices. Check that
-- each vertex was discovered earlier and no reachable edge was forgotten.
def replay (edges : List Edge) (done : List Nat) : List Nat → Bool
  | [] => edges.all fun e => !(decide (e.1 ∈ done)) || decide (e.2 ∈ done)
  | x :: xs =>
    !(decide (x ∈ done)) &&
    (edges.any fun e => decide (e.1 ∈ done) && e.2 == x) &&
    replay edges (x :: done) xs

theorem replay_exact (edges : List Edge) (root : Nat) (done rest : List Nat)
    (seed : root ∈ done) (prior : ∀ v ∈ done, Reach edges root v)
    (unique : done.Nodup) (ok : replay edges done rest = true) :
    (rest.reverse ++ done).Nodup ∧
    ∀ v, v ∈ rest.reverse ++ done ↔ Reach edges root v := by
  induction rest generalizing done with
  | nil =>
    simp only [replay, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at ok
    simp only [List.reverse_nil, List.nil_append]
    refine ⟨unique, fun v => ⟨prior v, ?_⟩⟩
    intro h
    induction h with
    | start => exact seed
    | hop h e ih => exact (ok _ e).resolve_left (fun neg => neg ih)
  | cons x xs ih =>
    simp only [replay, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨fresh, ⟨e, member, seen, rfl⟩⟩, valid⟩ := ok
    have discovered : Reach edges root e.2 := .hop (prior _ seen) member
    have next : ∀ v ∈ e.2 :: done, Reach edges root v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact discovered
      · exact prior _ h
    simpa using ih _ (List.mem_cons_of_mem _ seed) next (List.nodup_cons.mpr ⟨fresh, unique⟩) valid

theorem exact_order (edges : List Edge) (root : Nat) (order : List Nat)
    (ok : replay edges [root] order = true) :
    (root :: order).Nodup ∧ ∀ v, v ∈ root :: order ↔ Reach edges root v := by
  obtain ⟨unique, exactSet⟩ := replay_exact edges root [root] order (by simp)
    (by intro v h; simp at h; subst v; exact .start) (by simp) ok
  have h : (root :: order).reverse.Nodup := by simpa using unique
  exact ⟨(List.reverse_perm _).nodup h, by simpa [or_comm] using exactSet⟩

end Worklist

namespace Worklist
open Ownership

-- A queue removes each vertex at most once. Each discovery consumes an
-- edge, so the root plus the number of edges bounds the necessary fuel.
-- exact_order independently checks both reachability and closure.
def discover (edges : List Edge) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen | _, [], seen => seen.reverse
  | fuel+1, v :: todo, seen =>
    let next := edges.foldl (fun (state : List Nat × List Nat) e =>
      if e.1 == v && !state.2.contains e.2 then
        (e.2 :: state.1, e.2 :: state.2)
      else state) ([], seen)
    discover edges fuel (todo ++ next.1.reverse) next.2

def orderFromZero (edges : List Edge) : List Nat :=
  (discover edges (edges.length + 1) [0] [0]).drop 1

def containsTarget (edges : List Edge) (target : Nat) (expected : Bool) : Bool :=
  let order := orderFromZero edges
  replay edges [0] order && ((0 :: order).contains target == expected)

theorem found (edges : List Edge) (target : Nat)
    (ok : containsTarget edges target true = true) : Reach edges 0 target := by
  simp only [containsTarget, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
  exact ((exact_order edges 0 _ ok.1).2 target).mp ok.2

theorem absent (edges : List Edge) (target : Nat)
    (ok : containsTarget edges target false = true) : ¬ Reach edges 0 target := by
  simp only [containsTarget, Bool.and_eq_true, beq_iff_eq, Bool.eq_false_iff] at ok
  exact fun h => ok.2 (List.contains_iff_mem.mpr (((exact_order edges 0 _ ok.1).2 target).mpr h))

end Worklist

theorem Ownership.overCapacity (limit : Nat) :
    ∃ k, Ownership.sizeAfter limit false k > limit := by
  exact ⟨limit+1, by rw [Ownership.unbounded]; omega⟩
