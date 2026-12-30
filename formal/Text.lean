import Std

namespace Replay

abbrev Units := List Nat

def lower (xs : Units) := xs.map fun n => if 65 ≤ n ∧ n ≤ 90 then n + 32 else n
def upper (xs : Units) := xs.map fun n => if 97 ≤ n ∧ n ≤ 122 then n - 32 else n
def startsWith (xs needle : Units) := xs.take needle.length == needle
def suffix (xs needle : Units) := startsWith xs.reverse needle.reverse

def contains : Units → Units → Bool
  | [], needle => needle.isEmpty
  | x :: xs, needle => startsWith (x :: xs) needle || contains xs needle

def splitAux (sep : Units) : Nat → Units → Units → List Units
  | 0, _, acc => [acc.reverse]
  | _ + 1, [], acc => [acc.reverse]
  | n + 1, x :: xs, acc =>
    if startsWith (x :: xs) sep then acc.reverse :: splitAux sep n ((x :: xs).drop sep.length) []
    else splitAux sep n xs (x :: acc)

def split (xs sep : Units) := splitAux sep xs.length xs []

inductive Rx where
  | empty | start | finish
  | boundary (positive : Bool)
  | char (mask : Nat) | star (mask : Nat)
  | ahead (mask : Nat) (positive : Bool)
  | behind (mask : Nat) (positive : Bool)
  | seq (a b : Rx) | alt (a b : Rx)

abbrev Cont := Option Nat → Units → Bool

def word : Option Nat → Bool
  | none => false
  | some n => decide (n = 95 ∨ (48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122))

def member (mask : Nat) : Option Nat → Bool
  | none => false
  | some n => mask.testBit n

def repeatChar (mask : Nat) (k : Cont) : Cont
  | prev, [] => k prev []
  | prev, x :: xs => k prev (x :: xs) || (mask.testBit x && repeatChar mask k (some x) xs)

def eval : Rx → Cont → Cont
  | .empty, k => k
  | .start, k => fun prev xs => prev.isNone && k prev xs
  | .finish, k => fun prev xs => xs.isEmpty && k prev xs
  | .boundary pos, k => fun prev xs => ((word prev != word xs.head?) == pos) && k prev xs
  | .char mask, k => fun _ xs => match xs with
    | [] => false
    | x :: rest => mask.testBit x && k (some x) rest
  | .star mask, k => repeatChar mask k
  | .ahead mask pos, k => fun prev xs => (member mask xs.head? == pos) && k prev xs
  | .behind mask pos, k => fun prev xs => (member mask prev == pos) && k prev xs
  | .seq a b, k => eval a (eval b k)
  | .alt a b, k => fun prev xs => eval a k prev xs || eval b k prev xs

def scan (k : Cont) : Cont
  | prev, [] => k prev []
  | prev, x :: xs => k prev (x :: xs) || scan k (some x) xs

def run (rx : Rx) (xs : Units) := scan (eval rx (fun _ _ => true)) none xs

end Replay
