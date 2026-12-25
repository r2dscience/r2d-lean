import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two counts in an oblique comparison

A, B and d stand for the two squared lengths and the dot product. X,Y,Z
are the unnormalized shell coordinates. Products have been cleared of
the common denominator 1 + t², which is strictly positive.
-/
namespace R2D204.Angle

theorem unit_axis (t : ℝ) :
    (1-t^2)^2 + (2*t)^2 = (1+t^2)^2 := by ring

theorem tilted_counts (A B d t : ℝ) :
    let p := A + 2*t*d + t^2*B
    let q := B - 2*t*d + t^2*A
    p + q = (1+t^2)*(A+B) ∧ p - q = (1-t^2)*(A-B) + 2*t*(2*d) := by
  dsimp
  constructor <;> ring

theorem recover_dot {A B d t X Z : ℝ} (ht : 0 < t) (hZ : Z = A - B)
    (hw : (1-t^2)*Z + 2*t*X = (A + 2*t*d + t^2*B) - (B - 2*t*d + t^2*A)) :
    X = 2*d := by
  apply mul_left_cancel₀ (show 2*t ≠ 0 from (mul_pos two_pos ht).ne')
  rw [hZ, (tilted_counts A B d t).2] at hw
  exact add_left_cancel hw

theorem remaining_square {A B d X Y Z : ℝ} (hZ : Z = A-B) (hX : X = 2*d)
    (shell : X^2 + Y^2 + Z^2 = (A+B)^2) :
    Y^2 = 4*(A*B - d^2) := by
  rw [hZ, hX] at shell
  linear_combination shell

theorem line_excluded {a b Y : ℝ} (h : Y^2 = 4*(a^2*b^2 - (a*b)^2)) :
    Y = 0 := by
  rw [mul_pow, sub_self, mul_zero] at h
  exact sq_eq_zero_iff.mp h

theorem plane_determinant (p q r s : ℝ) :
    (p^2 + q^2)*(r^2 + s^2) - (p*r + q*s)^2 = (p*s - q*r)^2 := by ring

theorem plane_alternatives {p q r s Y : ℝ}
    (h : Y^2 = 4*((p^2+q^2)*(r^2+s^2) - (p*r+q*s)^2)) :
    Y = 2*(p*s - q*r) ∨ Y = -(2*(p*s - q*r)) := by
  rw [plane_determinant] at h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [h]
  ring

end R2D204.Angle
