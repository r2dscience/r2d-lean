import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Keep the support and change the circular reading

Take N = 1 − m/R, H = 1. The turning polynomial is a quartic.
The slope of the angle ratio at zero is 3/2 at every fixed radial mark.
-/
namespace R2D210.Control
noncomputable section
set_option autoImplicit false

def lapse (m R : ℝ) : ℝ := 1 - m / R

def F (x A B y : ℝ) : ℝ :=
  A + 2*B*y - (1+x*B)*y^2 + 2*x*y^3 - x^2*y^4

def coef (e x : ℝ) : ℝ := (1-2*x)*(1-(1+e^2)*x)/(1-x)

def rem (x B e y : ℝ) : ℝ :=
  1 + x*B - (4+2*y)*x + (y^2+2*y+3+e^2)*x^2

variable {x e y A B D : ℝ}

theorem gradient (m R : ℝ) (hr : 0 < R) :
    HasDerivAt (lapse m) (m/R^2) R := by
  have h := (hasDerivAt_const R m).div (hasDerivAt_id' R) hr.ne'
  exact (h.const_sub 1).congr_deriv (by ring)

/-- In units with c = 1, the first quantity is the support multiplied
by R². The second is the circular rate squared multiplied by R³. -/
theorem readings (m R : ℝ) (hr : 0 < R) :
    R^2 * deriv (lapse m) R = m ∧
    R^2 * lapse m R * deriv (lapse m) R = m*(1-m/R) := by
  rw [(gradient m R hr).deriv]
  unfold lapse
  constructor <;> field_simp
  ring

theorem clock (k E x y : ℝ) :
    k*E^2 - (1-x*y)^2*(k+y^2) = F x ((E^2-1)*k) (x*k) y := by
  unfold F
  ring

theorem endpoint_coefficient (he : e ≠ 0) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) :
    B*(1-x) = (1-2*x)*(1-(1+e^2)*x) := by
  unfold F at hp ha
  apply mul_left_cancel₀ he
  linear_combination (hp-ha)/4

theorem solved (he : e ≠ 0) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) (hx : x < 1) : B = coef e x :=
  (eq_div_iff (sub_pos.mpr hx).ne').mpr (endpoint_coefficient he hp ha)

theorem factorization (he : e ≠ 0) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) (y : ℝ) :
    F x A B y = (e^2 - (y-1)^2) * rem x B e y := by
  unfold F at hp ha ⊢
  unfold rem
  apply mul_left_cancel₀ he
  linear_combination (e+y-1)/2 * hp + (e-y+1)/2 * ha

theorem positive (hx : 0 ≤ x) (hb : (6+2*e)*x < 1) (hB : 0 ≤ B)
    (hy : y ≤ 1+e) : 0 < rem x B e y := by
  have hy' : (4+2*y)*x < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy) hx]
  have hs : 0 ≤ y^2+2*y+3+e^2 := by nlinarith [sq_nonneg (y+1), sq_nonneg e]
  unfold rem
  linarith [mul_nonneg hx hB, mul_nonneg hs (sq_nonneg x)]

theorem return_ratio (he : 0 < e) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) (hx : 0 ≤ x) (hb : (6+2*e)*x < 1) (hB : 0 ≤ B)
    (hl : 1-e < y) (hr : y < 1+e) (hd : 0 < D)
    (h : D^2 * F x A B y = (1-x*y)^2 * (e^2 - (y-1)^2)) :
    D = (1-x*y) / Real.sqrt (rem x (coef e x) e y) := by
  have hx' : x < 1 := by nlinarith
  rw [← solved he.ne' hp ha hx']
  rw [factorization he.ne' hp ha] at h
  have hg : 0 < e^2 - (y-1)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)]
  have hc := positive hx hb hB hr.le
  have hw : 0 < 1-x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) hx]
  apply (eq_div_iff (Real.sqrt_pos_of_pos hc).ne').mpr
  apply (sq_eq_sq₀ (by positivity) hw.le).mp
  rw [mul_pow,Real.sq_sqrt hc.le]
  apply mul_right_cancel₀ hg.ne'
  linear_combination h

theorem coefficient_slope (e : ℝ) :
    HasDerivAt (coef e) (-(2+e^2)) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have a := (d.const_mul 2).const_sub 1
  have b := (d.const_mul (1+e^2)).const_sub 1
  exact ((a.mul b).div (d.const_sub 1) (by norm_num)).congr_deriv
    (by norm_num; ring)

theorem rem_slope (e y : ℝ) :
    HasDerivAt (fun x => rem x (coef e x) e y) (-(3+2*y)) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have a := (d.mul (coefficient_slope e)).const_add 1
  have b := a.sub (d.const_mul (4+2*y))
  have c := b.add ((d.pow 2).const_mul (y^2+2*y+3+e^2))
  exact c.congr_deriv (by norm_num [coef]; ring)

theorem angle_slope (e y : ℝ) :
    HasDerivAt (fun x => (1-x*y)/Real.sqrt (rem x (coef e x) e y)) (3/2) 0 := by
  have d := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_sub 1
  have s := (rem_slope e y).sqrt (by norm_num [rem])
  exact (d.div s (by norm_num [rem])).congr_deriv (by norm_num [rem]; ring)

end
end R2D210.Control
