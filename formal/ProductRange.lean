import Std
namespace RuleCert
-- A hint is useful only after both operand bounds have been proved from
-- the original domain. The generator never adds them as assumptions.
theorem product_range (x y lo hi : Int)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    min (min (lo*lo) (lo*hi)) (min (hi*lo) (hi*hi)) ≤ x*y ∧
    x*y ≤ max (max (lo*lo) (lo*hi)) (max (hi*lo) (hi*hi)) := by
  have scale (a : Int) :
      min (a*lo) (a*hi) ≤ a*y ∧ a*y ≤ max (a*lo) (a*hi) := by
    by_cases s : 0 ≤ a
    · have := Int.mul_le_mul_of_nonneg_left hy.1 s
      have := Int.mul_le_mul_of_nonneg_left hy.2 s
      omega
    · have := Int.mul_le_mul_of_nonpos_left (a := a) (by omega) hy.1
      have := Int.mul_le_mul_of_nonpos_left (a := a) (by omega) hy.2
      omega
  have := scale lo
  have := scale hi
  by_cases s : 0 ≤ y
  · have := Int.mul_le_mul_of_nonneg_right hx.1 s
    have := Int.mul_le_mul_of_nonneg_right hx.2 s
    omega
  · have := Int.mul_le_mul_of_nonpos_right hx.1 (show y ≤ 0 by omega)
    have := Int.mul_le_mul_of_nonpos_right hx.2 (show y ≤ 0 by omega)
    omega
#print axioms product_range
end RuleCert
