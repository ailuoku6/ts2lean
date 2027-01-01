import Std
namespace RuleCert
-- A hint is useful only after both operand bounds have been proved from
-- the original domain. The generator never adds them as assumptions.
theorem product_box (x y xl xh yl yh : Int)
    (hx : xl ≤ x ∧ x ≤ xh) (hy : yl ≤ y ∧ y ≤ yh) :
    min (min (xl*yl) (xl*yh)) (min (xh*yl) (xh*yh)) ≤ x*y ∧
    x*y ≤ max (max (xl*yl) (xl*yh)) (max (xh*yl) (xh*yh)) := by
  have scale (a : Int) :
      min (a*yl) (a*yh) ≤ a*y ∧ a*y ≤ max (a*yl) (a*yh) := by
    by_cases s : 0 ≤ a
    · have := Int.mul_le_mul_of_nonneg_left hy.1 s
      have := Int.mul_le_mul_of_nonneg_left hy.2 s
      omega
    · have := Int.mul_le_mul_of_nonpos_left (a := a) (by omega) hy.1
      have := Int.mul_le_mul_of_nonpos_left (a := a) (by omega) hy.2
      omega
  have := scale xl
  have := scale xh
  by_cases s : 0 ≤ y
  · have := Int.mul_le_mul_of_nonneg_right hx.1 s
    have := Int.mul_le_mul_of_nonneg_right hx.2 s
    omega
  · have := Int.mul_le_mul_of_nonpos_right hx.1 (show y ≤ 0 by omega)
    have := Int.mul_le_mul_of_nonpos_right hx.2 (show y ≤ 0 by omega)
    omega
#print axioms product_box

theorem product_range (x y lo hi : Int)
    (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    min (min (lo*lo) (lo*hi)) (min (hi*lo) (hi*hi)) ≤ x*y ∧
    x*y ≤ max (max (lo*lo) (lo*hi)) (max (hi*lo) (hi*hi)) := by
  exact product_box x y lo hi lo hi hx hy
#print axioms product_range
end RuleCert
