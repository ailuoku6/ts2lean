import { mkdtempSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { test } from 'node:test'
import { core, kernel } from './pair-helpers.ts'

// Exercise the actual Lean definitions independently of TS extraction.
// Both sides are kernel proofs. A failed proof never counts as a negative.
const setup = `
namespace Examples
open TsCore
def inc : Cmd Nat := .assign (· + 1)
def twice : Cmd Nat := .assign (· * 2)
def guarded : Cmd Nat := .guard (· > 0)
def choose : Cmd Nat := .branch (· > 0) inc twice
attribute [local simp] inc guarded choose twice
def down : Cmd Nat := .loop (· > 0) (fun _ => True) id (.assign (· - 1))
`
function rules(name: string, positive: string, negative: string) {
  test('P0-' + name, () => {
    const path = join(mkdtempSync(join(tmpdir(), 'ts2lean-rule-')), 'Pair.lean')
    kernel(
      path,
      core +
        setup +
        `
theorem accepted : ${positive}
theorem rejected : ¬ (${negative.split(' := by')[0]}) := by${negative.split(' := by')[1]}
#print axioms accepted
#print axioms rejected
end Examples
`,
      ['Examples.accepted', 'Examples.rejected'],
    )
  })
}
function run(name: string, cmd: string, start: number, end: number, wrong: number, derivation: string) {
  const statement = `Runs ${cmd} ${start}`
  rules(
    '14 Runs ' + name,
    `${statement} ${end} := by exact ${derivation}`,
    `${statement} ${wrong} := by
  intro h
  have bad := deterministic accepted h
  omega`,
  )
}
run('assign', 'inc', 1, 2, 1, '.assign _ _')
run('guard keeps state', 'guarded', 1, 1, 2, '.guard (by decide)')
rules(
  '14 Runs failed guard',
  'Runs guarded 1 1 := by exact .guard (by decide)',
  'Runs guarded 0 0 := by intro h; cases h; contradiction',
)
run('seq threads intermediate state', '(.seq inc twice)', 2, 6, 5, '.seq (.assign _ _) (.assign _ _)')
run('left', 'choose', 2, 3, 4, '.left (by decide) (.assign _ _)')
run('right', 'choose', 0, 0, 1, '.right (by decide) (.assign _ _)')
run('done', 'down', 0, 0, 1, '.done (by decide)')
run(
  'more',
  'down',
  2,
  0,
  1,
  '.more (by decide) (.assign _ _) (.more (by decide) (.assign _ _) (.done (by decide)))',
)
rules(
  '14 Runs sequence cannot skip failed guard',
  'Runs (.seq inc guarded) 0 1 := by exact .seq (.assign _ _) (.guard (by decide))',
  'Runs (.seq guarded inc) 0 1 := by intro h; cases h with | seq before _ => cases before; contradiction',
)
function wp(name: string, good: string, bad: string) {
  rules('15 wp ' + name, `wp ${good} := by simp [wp]`, `wp ${bad} := by simp [wp]`)
}
wp('assignment postcondition', 'inc (· = 2) 1', 'inc (· = 1) 1')
wp('guard false', 'guarded (· = 1) 1', 'guarded (· = 0) 0')
wp('guard postcondition', 'guarded (· = 1) 1', 'guarded (· = 0) 1')
wp('sequence order', '(.seq inc twice) (· = 6) 2', '(.seq twice inc) (· = 6) 2')
wp('sequence second guard', '(.seq inc guarded) (· = 1) 0', '(.seq guarded inc) (· = 1) 0')
wp('branch true', 'choose (· = 3) 2', 'choose (· = 4) 2')
wp('branch false', 'choose (· = 0) 0', 'choose (· = 1) 0')
const valid = 'wp down (· = 0) 2 := by simp only [down, wp, id_eq]; grind'
rules(
  '15 wp loop initialization',
  valid,
  'wp (.loop (· > 0) (· < 2) id (.assign (· - 1))) (· = 0) (2:Nat) := by intro h; exact (by decide : ¬ (2:Nat)<2) h.1',
)
rules(
  '15 wp loop preservation',
  valid,
  'wp (.loop (· > 0) (· > 0) id (.assign (· - 1))) (· = 0) (2:Nat) := by intro h; have bad := (h.2.1 1 (by decide) (by decide)).1; contradiction',
)
rules(
  '15 wp loop strict descent',
  valid,
  'wp (.loop (· > 0) (fun _ => True) id (.assign id)) (· = 0) (2:Nat) := by intro h; have bad := (h.2.1 1 trivial (by decide)).2; contradiction',
)
rules(
  '15 wp loop exit',
  valid,
  'wp down (· = 1) 2 := by intro h; have bad := h.2.2 0 trivial (by decide); contradiction',
)
rules(
  '15 sound existence',
  '∃ t, Runs down 2 t ∧ t = 0 := by apply sound; simp only [down,wp,id_eq]; grind',
  '∃ t, Runs down 2 t ∧ t = 1 := by obtain ⟨_,r,rfl⟩ := accepted; rintro ⟨_,s,rfl⟩; have bad := deterministic r s; omega',
)
rules(
  '15 allResults and determinism',
  '∀ t, Runs down 2 t → t=0 := by intro t run; exact allResults (q:=(· = 0)) (by simp only [down,wp,id_eq]; grind) run',
  '∀ t, Runs down 2 t → t=1 := by intro h; obtain ⟨t,r,_⟩ := sound down (· = 0) 2 (by simp only [down,wp,id_eq]; grind); have bad := h t r; omega',
)
rules(
  '15 foldInvariant base',
  '(List.foldl Nat.add 0 [] = 0) := by rfl',
  '(List.foldl Nat.add 1 [] = 0) := by decide',
)
rules(
  '15 foldInvariant inductive step',
  '∀ xs : List Int, 0 ≤ xs.foldl (fun s x => s + (x.natAbs : Int)) (0:Int) := by intro xs; apply foldInvariant (fun s : Int => 0 ≤ s) <;> intros <;> omega',
  '∀ xs : List Int, 0 ≤ xs.foldl (fun s x => s + x) (0:Int) := by intro h; have bad := h [-1]; contradiction',
)
