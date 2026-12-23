import F0
import F4
theorem diagonal (x : Int) :
    ts2lean.F4.f2 x x = 4 * ts2lean.F0.f0 x := by
  have h := ts2lean.F4.f2_spec1 x x rfl
  simp only [ts2lean.F4.f2_post1, decide_eq_true_eq] at h
  rw [h]
  unfold ts2lean.F0.f0
  grind
#print axioms diagonal
