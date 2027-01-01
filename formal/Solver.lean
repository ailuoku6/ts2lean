import Lean.Data.Json
import Std

/-!
Data-only proposal engine for closed scalar obligations. This program runs
separately from the checker. Neither an evaluation nor an exhausted search is
a proof. The checker instantiates the original proposition and audits Lean's
kernel proof in a fresh process.
-/
namespace TsSolver
open Lean

abbrev Row := Array Int
inductive Op where
  | add | sub | mul | div | rem | lt | le | gt | ge | eq | both | either | imp
  deriving BEq, Inhabited

inductive Term where
  | lit (n : Int)
  | col (i : Nat)
  | flag (v : Bool)
  | leak (event : Nat)
  | neg (t : Term)
  | ite (c a b : Term)
  | bin (op : Op) (a b : Term)
  deriving Inhabited

def Op.cmp : Op → Bool
  | .lt | .le | .gt | .ge | .eq => true
  | _ => false

def operator : String → Except String Op
  | "+" => .ok .add
  | "-" => .ok .sub
  | "*" => .ok .mul
  | "/" => .ok .div
  | "%" => .ok .rem
  | "<" => .ok .lt
  | "<=" => .ok .le
  | ">" => .ok .gt
  | ">=" => .ok .ge
  | "=" => .ok .eq
  | "and" => .ok .both
  | "or" => .ok .either
  | "implies" => .ok .imp
  | _ => .error "unknown formula operator"

def decimal (j : Json) : Except String Int := do
  let s ← j.getStr?
  let some n := s.toInt? | throw "invalid decimal"
  return n

-- The Boolean component is the sort (true for propositions).
partial def parse (width : Nat) (j : Json) (depth := 0) : Except String (Term × Bool) := do
  if depth > 256 then throw "formula depth"
  let args ← j.getArr?
  let some head := args[0]? | throw "empty term"
  let op ← head.getStr?
  let read := fun (i : Nat) => parse width args[i]! (depth + 1)
  match op, args.size with
  | "int", 2 => return (.lit (← decimal args[1]!), false)
  | "var", 2 =>
    let i ← args[1]!.getNat?
    if i >= width then throw "bad column"
    return (.col i, false)
  | "true", 1 | "false", 1 => return (.flag (op == "true"), true)
  | "released", 2 | "liveCount", 2 =>
    let mut live : Std.HashSet Nat := {}
    let events ← args[1]!.getArr?
    for e in events do
      let id ← (← e.getObjVal? "id").getNat?
      match ← (← e.getObjVal? "event").getStr? with
      | "acquire" => live := live.insert id
      | "release" => live := live.erase id
      | _ => throw "bad trace"
    if op == "released" then
      for i in [:events.size] do
        let e := events[i]!
        if (← (← e.getObjVal? "event").getStr?) == "acquire" &&
            live.contains (← (← e.getObjVal? "id").getNat?) then return (.leak i, true)
      return (.flag true, true)
    return (.lit live.size, false)
  | "not", 2 =>
    let (a, true) ← read 1 | throw "expected proposition"
    return (.neg a, true)
  | "ite", 4 =>
    let (c, true) ← read 1 | throw "expected condition"
    let (a, p) ← read 2
    let (b, q) ← read 3
    if p != q then throw "branch sort mismatch"
    return (.ite c a b, p)
  | _, 3 =>
    let k ← operator op
    let (a, p) ← read 1
    let (b, q) ← read 2
    let logic := k == .both || k == .either || k == .imp
    if p != q || (k != .eq && p != logic) then throw "operand sort mismatch"
    return (.bin k a b, logic || k.cmp)
  | _, _ => throw "invalid arity"

def prop (width : Nat) (j : Json) : Except String Term := do
  let (t, true) ← parse width j | throw "expected proposition"
  return t

def bit (b : Bool) : Int := if b then 1 else 0

-- Booleans use 0/1 after sort checking. tdiv/tmod implement truncation
-- toward zero, including Lean's total definitions for a zero divisor.
def eval (row : Row) : Term → Int
  | .lit n => n
  | .col i => row[i]!
  | .flag b => bit b
  | .leak _ => 0
  | .neg a => bit (eval row a == 0)
  | .ite c a b => if eval row c != 0 then eval row a else eval row b
  | .bin op a b =>
    let x := eval row a
    match op with
    | .both => if x == 0 then 0 else eval row b
    | .either => if x != 0 then 1 else eval row b
    | .imp => if x == 0 then 1 else eval row b
    | .eq => bit (x == eval row b)
    | .lt => bit (x < eval row b)
    | .le => bit (x ≤ eval row b)
    | .gt => bit (x > eval row b)
    | .ge => bit (x ≥ eval row b)
    | .add => x + eval row b
    | .sub => x - eval row b
    | .mul => x * eval row b
    | .div => x.tdiv (eval row b)
    | .rem => x.tmod (eval row b)

structure Column where
  kind : String
  fixed : Option Row
  deriving Inhabited

structure Problem where
  cols : Array Column
  domain : Term
  pre : Term
  goals : Array Term
  interval : Option Row

def readProblem (j : Json) : Except String Problem := do
  let vars ← (← j.getObjVal? "columns").getArr?
  if vars.size > 64 then throw "too many variables"
  let mut cols := #[]
  for v in vars do
    let kind ← (← v.getObjVal? "kind").getStr?
    let fixed ← v.getObjVal? "fixed"
    if kind == "utf16Length" && (cols.back?.map Column.kind != some "string") then
      throw "orphan length"
    let values ← if fixed == .null then pure none else do
      pure (some (← (← fixed.getArr?).mapM decimal))
    cols := cols.push (Column.mk kind values)
  let domain ← prop cols.size (← j.getObjVal? "domain")
  let pre ← prop cols.size (← j.getObjVal? "pre")
  let goals ← (← (← j.getObjVal? "goals").getArr?).mapM (prop cols.size)
  let interval : Option Row ← fromJson? (← j.getObjVal? "interval")
  if let some ends := interval then
    if ends.size != 2 || ends[0]! > ends[1]! then throw "invalid interval"
  return { cols, domain, pre, goals, interval }

def unique (xs : Array Int) (n : Int) := if xs.contains n then xs else xs.push n

def constants (acc : Row) (t : Term) : Row :=
  if acc.size >= 64 then acc else
  match t with
  | .lit n => #[n,n+1,n-1,-n].foldl unique acc
  | .bin _ a b => constants (constants acc a) b
  | .neg a => constants acc a
  | .ite c a b => constants (constants (constants acc c) a) b
  | _ => acc

def safeMax : Int := 9007199254740991

def sets (p : Problem) : Array Row := Id.run do
  let ns := constants (constants #[0,1,-1,2,-2] p.pre) p.domain
  let ns := p.goals.foldl constants ns
  let ns := (unique (unique ns safeMax) (-safeMax)).take 64
  return p.cols.map fun v => v.fixed.getD ns

def textLength (n : Int) : Int := Id.run do
  let mut id := n.toNat
  let mut len := 0
  for _ in [:257] do
    if id == 0 then break
    id := (id-1) / 65536
    len := len + 1
  return len

def validTextId (n : Int) : Bool := n >= 0 && n.toNat.log2 < 4112

def derive (cols : Array Column) (row : Row) : Option Row := Id.run do
  let mut out := row
  for i in [:cols.size] do
    if cols[i]!.kind == "string" && !validTextId out[i]! then return none
    if cols[i]!.kind == "utf16Length" then
      out := out.set! i (textLength out[i-1]!)
  return some out

structure State where
  count : Nat := 0
  feasible : Option Row := none
  hit : Option (Nat × Row) := none
  deriving Inhabited

def State.done (s : State) := s.hit.isSome || s.count >= 4096

def probe (p : Problem) (s : State) (candidate : Row) : State := Id.run do
  if s.done then return s
  let some row := derive p.cols candidate | return s
  let mut next := { s with count := s.count + 1 }
  if eval row p.domain == 0 then return next
  if s.feasible.isNone && eval row p.pre != 0 then next := { next with feasible := some row }
  for i in [:p.goals.size] do
    if eval row p.goals[i]! == 0 then return { next with hit := some (i,row) }
  return next

-- Affine boundary proposals, with round-robin traversal across comparisons.
structure Line where
  const : Int
  coeff : Array (Nat × Int) := #[]
  deriving Inhabited

def linear : Term → Option Line
  | .lit n => some { const := n }
  | .col i => some ⟨0, #[(i,1)]⟩
  | .bin op x y => do
    guard (op == .add || op == .sub || op == .mul)
    let a ← linear x
    let b ← linear y
    if op == .mul then
      guard (a.coeff.isEmpty || b.coeff.isEmpty)
      let (term, k) := if a.coeff.isEmpty then (b,a.const) else (a,b.const)
      return ⟨term.const*k, term.coeff.map fun (i,c) => (i,c*k)⟩
    let s := if op == .add then (1:Int) else -1
    let mut cs := a.coeff
    for (i,c) in b.coeff do
      if let some j := cs.findIdx? (·.1 == i) then
        let k := cs[j]!.2 + s*c
        cs := if k == 0 then cs.eraseIdx! j else cs.set! j (i,k)
      else cs := cs.push (i,s*c)
    guard (cs.size ≤ 2)
    return ⟨a.const + s*b.const, cs⟩
  | _ => none

def Term.children : Term → List Term
  | .bin _ x y => [x,y]
  | .neg x => [x]
  | .ite c a b => [c,a,b]
  | _ => []

def boundaries (p : Problem) (seed : Row) : Array (Array Row) := Id.run do
  let mut tasks := #[]
  let mut todo := p.pre :: p.goals.toList
  let ends := p.interval.getD #[-safeMax,safeMax]
  while !todo.isEmpty && tasks.size < 512 do
    let t := todo.head!
    todo := t.children ++ todo.tail!
    let .bin op x y := t | continue
    if !op.cmp then continue
    let some l := linear (.bin .sub x y) | continue
    if l.coeff.isEmpty || !l.coeff.all (fun (i,_) => ["bigint","number"].contains p.cols[i]!.kind) then continue
    let mut batch := #[]
    for (i,a) in l.coeff do
      if a == 0 then continue
      let other := l.coeff.find? (·.1 != i)
      let anchors := match other with
        | some (j,_) => (#[0,1] ++ ends).foldl unique #[seed[j]!]
        | none => #[0]
      for v in anchors do
        let target := -l.const - (other.map fun (_,c) => c*v).getD 0
        if op == .eq && target.tmod a != 0 then continue
        let n := target.tdiv a
        for k in (if op == .eq then #[n] else #[n,n-1,n+1]) do
          let row := seed.set! i k
          batch := batch.push ((other.map fun (j,_) => row.set! j v).getD row)
    tasks := tasks.push batch
  return tasks

structure Bounds where
  lo : Option Int := none
  hi : Option Int := none
  excluded : Row := #[]
  deriving Inhabited

abbrev Box := Array Bounds

def Bounds.allows (b : Bounds) (n : Int) : Bool :=
  b.lo.all (· ≤ n) && b.hi.all (n ≤ ·) && !b.excluded.contains n

def tighten (op : Op) (rev truth : Bool) (b : Bounds) (n : Int) : Bounds :=
  let lower := fun (k : Int) => { b with lo := some (max k (b.lo.getD k)) }
  let upper := fun (k : Int) => { b with hi := some (min k (b.hi.getD k)) }
  if op == .eq then
    if truth then { lower n with hi := (upper n).hi }
    else if b.excluded.size < 64 then { b with excluded := unique b.excluded n } else b
  else
    let delta := bit ((op == .lt || op == .gt) == truth)
    if ((op == .gt || op == .ge) != rev) == truth then lower (n+delta) else upper (n-delta)

def restrict (box : Box) (t : Term) (truth : Bool) : Option Box := do
  if let .flag v := t then guard (v == truth)
  let .bin op a b := t | return box
  if !op.cmp then return box
  let some (i,n,rev) := (match a,b with
    | .col i, .lit n => some (i,n,false)
    | .lit n, .col i => some (i,n,true)
    | _,_ => none) | return box
  let r := tighten op rev truth box[i]! n
  if let (some l, some h) := (r.lo,r.hi) then
    guard (l < h || (l == h && r.allows l))
  return box.set! i r

-- Only unconditional conjuncts can supply bounds to a universal proof.
def conjuncts (box : Box) (truth : Bool) : Term → Box
  | .neg v => conjuncts box (!truth) v
  | .bin .both a b => if truth then conjuncts (conjuncts box true a) true b else box
  | .bin .either a b => if truth then box else conjuncts (conjuncts box false a) false b
  | t => (restrict box t truth).getD box

def choices (v : Column) (r : Bounds) (len : Option Bounds) : Row := Id.run do
  let mut xs : Row := #[0,1,-1]
  if let some fixed := v.fixed then xs := fixed
  else
    for x in r.excluded do xs := unique (unique xs (x+1)) (x-1)
    if let some n := r.lo then xs := unique xs n
    if let some n := r.hi then xs := unique xs n
    if let some n := len.bind (·.lo) then
      if v.kind == "string" && n > 0 && n ≤ 256 then
        let mut id := 0
        for _ in [:n.toNat] do id := id * 65536 + 98
        xs := unique xs id
  return xs.filter fun x => r.allows x && (v.kind != "string" ||
    (validTextId x && len.all fun l => l.allows (textLength x)))

def candidates (cols : Array Column) (box : Box) : Array Row := Id.run do
  let mut sets := #[]
  for i in [:cols.size] do
    let xs := choices cols[i]! box[i]! box[i+1]?
    if xs.isEmpty then return #[]
    sets := sets.push xs
  let seed := sets.map (·[0]!)
  let low := sets.map fun xs => xs.foldl min xs[0]!
  let high := sets.map fun xs => xs.foldl max xs[0]!
  let mixed := fun (a b : Row) => a.mapIdx fun i n => if i%2 == 1 then b[i]! else n
  let mut rows := #[seed]
  for r in #[low,high,mixed low high,mixed high low] do
    if !rows.contains r then rows := rows.push r
  for i in [:cols.size] do
    let r := box[i]!
    if cols[i]!.kind == "utf16Length" || (r.lo.isNone && r.hi.isNone && r.excluded.isEmpty) then continue
    for n in sets[i]!.extract 1 4 do rows := rows.push (seed.set! i n)
  return rows

abbrev Path := List (Term × Bool)

-- Lazily explore the desired truth value of each path. A pre-safety goal
-- has its own guard and must not be restricted to the final precondition.
def guided (p : Problem) (init : State) : State := Id.run do
  let mut s := init
  let common := conjuncts (Array.replicate p.cols.size {}) true p.domain
  let mut fuel := 8192
  let mut attempts := 0
  for target in (p.pre,true) :: p.goals.toList.map (·,false) do
    let mut pending : List (Path × Box) := [([target],common)]
    let mut paths := 0
    while !pending.isEmpty && paths < 32 do
      if fuel == 0 || s.done then return s
      fuel := fuel - 1
      let (todo,box) := pending.head!
      pending := pending.tail!
      match todo with
      | [] =>
        paths := paths + 1
        for row in candidates p.cols box do
          if s.done || attempts >= 512 then return s
          attempts := attempts + 1
          s := probe p s row
      | (t,yes) :: rest =>
        match t with
        | .neg x => pending := ((x,!yes)::rest,box) :: pending
        | .ite c a b =>
          pending := ((c,true)::(a,yes)::rest,box) :: ((c,false)::(b,yes)::rest,box) :: pending
        | .bin op a b =>
          if op == .both || op == .either || op == .imp then
            let x := (a,if op == .imp then !yes else yes)
            let y := (b,yes)
            if (op == .both) == yes then pending := (x::y::rest,box) :: pending
            else pending := (x::rest,box) :: (y::rest,box) :: pending
          else if let some next := restrict box t yes then pending := (rest,next) :: pending
        | _ => if let some next := restrict box t yes then pending := (rest,next) :: pending
  return s

-- Enumerate a mixed-radix product. Derived length columns consume no digit.
def search (p : Problem) : State := Id.run do
  let mut s : State := {}
  if let some ends := p.interval then
    if !p.cols.isEmpty && p.cols.all (·.kind == "number") then
      for n in ends do s := probe p s (Array.replicate p.cols.size n)
  let xs := sets p
  let seed := xs.map fun vs => vs[0]?.getD 0
  let tasks := boundaries p seed
  let stop := s.count + 512
  for j in [:30] do
    let mut active := false
    for task in tasks do
      if s.done then return s
      if s.count >= stop then break
      if let some row := task[j]? then
        active := true
        s := probe p s row
    if !active then break
  let cols := xs.mapIdx fun i vs =>
    match p.cols[i]!.kind with
    | "utf16Length" => #[0]
    | "string" => vs.filter validTextId
    | _ => vs
  let mut digits := Array.replicate cols.size 0
  let mut more := cols.all (!·.isEmpty)
  let mut tried := false
  while more && !s.done do
    if !tried && (s.count >= 3584 || (s.count >= 1024 && s.feasible.isNone)) then
      s := guided p s
      tried := true
      if s.done then break
    s := probe p s (cols.mapIdx fun i vs => vs[digits[i]!]!)
    more := false
    for k in [:cols.size] do
      let i := cols.size-1-k
      let next := digits[i]! + 1
      if next < cols[i]!.size then
        digits := digits.set! i next
        more := true
        break
      digits := digits.set! i 0
  return if tried || s.done then s else guided p s

-- Hints are data, never Lean source. Each proposed rectangle must be
-- justified again by omega under that theorem's own hypotheses.
def products (width : Nat) (domain : Term) (interval : Option Row) (index : Nat)
    (goal : Term) : Array Json := Id.run do
  let mut box := conjuncts (Array.replicate width {}) true domain
  let mut target := goal
  for _ in [:256] do
    let .bin .imp a b := target | break
    box := conjuncts box true a
    target := b
  let mut todo := [target]
  let mut hints := #[]
  while !todo.isEmpty && hints.size < 16 do
    let t := todo.head!
    todo := t.children ++ todo.tail!
    let .bin .mul (.col x) (.col y) := t | continue
    let a := box[x]!
    let b := box[y]!
    let corners := match a.lo,a.hi,b.lo,b.hi with
      | some l, some h, some u, some v => #[l,h,u,v]
      | _,_,_,_ => (interval.map fun r => r ++ r).getD #[]
    let nums := corners.map toString
    if nums.size != 4 || nums.any (·.length > 64) then continue
    let hint := Json.arr #[toJson index, toJson x, toJson y, toJson nums]
    if !hints.contains hint then hints := hints.push hint
  return hints

-- Only the consequent of a path-specific release check locates a leak.
def leakSite : Term → Option Nat
  | .bin .imp _ goal => leakSite goal
  | .leak i => some i
  | _ => none

def solve (p : Problem) : Json := Id.run do
  let s := search p
  let mut hints := #[]
  if s.hit.isNone then
    for i in [:p.goals.size] do
      hints := hints ++ products p.cols.size p.domain p.interval i p.goals[i]!
  let row := (s.hit.map Prod.snd).orElse fun _ => s.feasible
  return Json.mkObj [
    ("kind", toJson (if s.hit.isSome then "refute" else if s.feasible.isSome then "prove" else "empty")),
    ("index", toJson (s.hit.map Prod.fst)),
    ("leak", toJson (s.hit.bind fun h => leakSite p.goals[h.1]!)),
    ("row", toJson (row.map fun vs => vs.map toString)),
    ("hints", Json.arr hints), ("probes", toJson s.count)]

-- Closed-form suggestions for finite evaluation. The host keeps the
-- original transitions and requires proofs of all equations and termination.
def inferLoop (j : Json) : Except String Json := do
  let xs ← (← j.getObjVal? "args").getArr?
  let base ← j.getObjVal? "base"
  let boolean ← (← j.getObjVal? "boolean").getBool?
  let args ← xs.mapM fun t => do return (← parse xs.size t).1
  let (exitTerm,sort) ← parse xs.size base
  if sort != boolean then throw "bad result sort"
  let same := fun (t : Term) (i : Nat) => match t with
    | .col k => k == i
    | _ => false
  let mut changed := none
  let mut dec := none
  for i in [:args.size] do
    let a := args[i]!
    if changed.isNone && !same a i then changed := some i
    if let .bin .sub v (.lit 1) := a then
      if same v i then
        dec := some i
        break
  let some rank := dec.orElse (fun _ => changed) | throw "No changing argument for induction"
  let mut summary := base
  let make := fun (op : String) (a b : Json) => Json.arr #[toJson op,a,b]
  let lit := fun (n : String) => Json.arr #[toJson "int",toJson n]
  let zero := lit "0"
  let x := Json.arr #[toJson "var",toJson rank]
  let positive := make ">" x zero
  let ite := fun (a b : Json) => Json.arr #[toJson "ite",positive,a,b]
  if dec.isSome && !boolean then
    if let .col i := exitTerm then
      if i == rank then summary := ite zero x
      else if let .bin op a b := args[i]! then
        if same a i then
          if op == .add && same b rank then
            let triangular := make "/" (make "*" x (make "+" x (lit "1"))) (lit "2")
            summary := make "+" base (ite triangular zero)
          else if let .lit n := b then
            if op == .add || op == .sub then
              summary := make (if op == .add then "+" else "-") base
                (make "*" (ite x zero) (lit (toString n)))
  return Json.mkObj [("rank",toJson rank),("summary",summary)]

def respond (line : String) : Except String Json := do
  let j ← Json.parse line
  if (← j.getObjVal? "schema") != toJson "ts2lean.solve/1" then throw "unknown solver protocol"
  let id ← (← j.getObjVal? "id").getNat?
  let result ← match j.getObjVal? "loops" with
    | .ok loops => do pure (Json.arr (← (← loops.getArr?).mapM inferLoop))
    | .error _ => do pure (solve (← readProblem j))
  return Json.mkObj [("schema",toJson "ts2lean.solve/1"), ("id",toJson id), ("result",result)]

end TsSolver

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match TsSolver.respond line with
      | .ok value => value
      | .error e => Lean.Json.mkObj [("error", .str e)]
    output.putStrLn result.compress
    output.flush
