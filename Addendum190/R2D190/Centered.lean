import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A fourth power passes every centered Cartesian comparison

Finite index types distinguish the positions of a list even when several
positions have the same value. Each ordered pair contributes exactly once.
For nonempty lists, both totals have the same positive denominator.
-/

namespace R2D190.Centered
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem fourth_difference (x y : ℝ) :
    (x + y)^4 - (-x + y)^4 = 8 * (x^3 * y) + 8 * (x * y^3) := by
  ring

/-- Only the products of first and third moments survive the subtraction. -/
theorem cartesian_difference (x : I → ℝ) (y : J → ℝ) :
    (∑ i, ∑ j, (x i + y j)^4) - (∑ i, ∑ j, (-x i + y j)^4) =
      8 * ((∑ i, (x i)^3) * (∑ j, y j)) +
      8 * ((∑ i, x i) * (∑ j, (y j)^3)) := by
  simp only [← sum_sub_distrib, fourth_difference, sum_add_distrib, ← mul_sum, ← sum_mul]

theorem centered_fourth (x : I → ℝ) (y : J → ℝ)
    (hx : (∑ i, x i) = 0) (hy : (∑ j, y j) = 0) :
    (∑ i, ∑ j, (x i + y j)^4) = (∑ i, ∑ j, (-x i + y j)^4) := by
  apply sub_eq_zero.mp
  rw [cartesian_difference, hx, hy]
  ring

theorem fourth_even (x : ℝ) : (-x)^4 = x^4 := by ring

theorem fourth_doubling (x : ℝ) : (2*x)^4 = 16 * x^4 := by ring

theorem fourth_counterexample :
    (0 : ℝ)^4 = 0 ∧ (0 : ℝ) < 1^4 ∧
    (2 : ℝ)^4 = 16 * 1^4 ∧ (2 : ℝ)^4 ≠ 4 * 1^4 := by
  norm_num

end R2D190.Centered
