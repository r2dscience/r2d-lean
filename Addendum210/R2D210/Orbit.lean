import R2D210.Mean
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # One radial return, measured in excess azimuthal turns -/
namespace R2D210.Orbit
noncomputable section
open Real MeasureTheory Filter Topology R2D210.Mean
set_option autoImplicit false

def avg (f : ℝ → ℝ) := (∫ u in (0:ℝ)..2*π, f u)/(2*π)
def q (e u : ℝ) := e*cos u
def v (x e u : ℝ) := (6+2*q e u)*x
def base (x e u : ℝ) := model x (q e u)
def advance (x e : ℝ) := avg (base x e)

variable {f g : ℝ → ℝ} {x e : ℝ}

theorem constant (r : ℝ) : avg (fun _ => r) = r := by
  rw [avg, intervalIntegral.integral_const, smul_eq_mul]
  field_simp

theorem add (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u + g u) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),add_div]

theorem sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun u => f u - g u) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),sub_div]

theorem mul (r : ℝ) (f : ℝ → ℝ) :
    avg (fun u => r*f u) = r * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

theorem bounds {a b : ℝ} (hf : Continuous f) (h : ∀ u, a ≤ f u ∧ f u ≤ b) :
    a ≤ avg f ∧ avg f ≤ b := by
  have mono {r s : ℝ → ℝ} (hr : Continuous r) (hs : Continuous s) (le : ∀ u, r u ≤ s u) :
      avg r ≤ avg s :=
    div_le_div_of_nonneg_right (intervalIntegral.integral_mono (by positivity)
      (hr.intervalIntegrable _ _) (hs.intervalIntegrable _ _) le) (by positivity)
  constructor
  · rw [← constant a]
    exact mono continuous_const hf (fun u => (h u).1)
  · rw [← constant b]
    exact mono hf continuous_const (fun u => (h u).2)

theorem cos_zero : avg cos = 0 := by simp [avg, integral_cos, sin_two_pi]
theorem cos_square : avg (fun u => cos u ^ 2) = 1/2 := by
  rw [avg, integral_cos_sq, sin_two_pi, sin_zero]
  field_simp
  ring

theorem moments (e : ℝ) : avg (q e) = 0 ∧ avg (fun u => (q e u)^2) = e^2/2 := by
  constructor
  · unfold q
    rw [mul, cos_zero,mul_zero]
  · simp only [q,mul_pow]
    rw [mul,cos_square]
    ring

theorem small (he : |e| ≤ 1) (u : ℝ) : |q e u| ≤ 1 := by
  rw [q,abs_mul]
  exact (mul_le_mul he (abs_cos_le_one u) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem range (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) (u : ℝ) :
    0 ≤ v x e u ∧ v x e u ≤ 1/2 := by
  obtain ⟨a,b⟩ := abs_le.mp (small he u)
  unfold v
  constructor
  · exact mul_nonneg (by linarith) hx
  · nlinarith

theorem pos (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) (u : ℝ) :
    0 < √(1-v x e u) := Real.sqrt_pos_of_pos (by linarith [(range he hx hu u).2])

theorem cq (e : ℝ) : Continuous (q e) := continuous_const.mul continuous_cos
theorem cv (x e : ℝ) : Continuous (v x e) :=
  (continuous_const.add (continuous_const.mul (cq e))).mul continuous_const
theorem cb (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) : Continuous (base x e) := by
  have h := (continuous_const (y:=(1:ℝ))).div
    (continuous_sqrt.comp ((continuous_const (y:=(1:ℝ))).sub (cv x e)))
    (fun u => (pos he hx hu u).ne')
  exact h.sub continuous_const

theorem polynomial (x e : ℝ) :
    avg (fun u => estimate (v x e u)) = 3*x + correction e*x^2 := by
  have rewrite_poly : (fun u => estimate (v x e u)) =
      fun u => (3*x+27/2*x^2) + (x+9*x^2)*q e u + (3/2*x^2)*(q e u)^2 := by
    funext u
    unfold estimate v
    ring
  rw [rewrite_poly, add (continuous_const.add (continuous_const.mul (cq e)))
    (continuous_const.mul ((cq e).pow 2)),
    add continuous_const (continuous_const.mul (cq e)), constant,
    mul, mul, (moments e).1, (moments e).2]
  unfold correction
  ring

theorem integral_bound (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    0 ≤ advance x e - (3*x + correction e*x^2) ∧
    advance x e - (3*x + correction e*x^2) ≤ 512*x^3 := by
  have c : Continuous (fun u => estimate (v x e u)) :=
    ((cv x e).div_const _).add (continuous_const.mul ((cv x e).pow 2))
  rw [advance, ← polynomial, ← sub (cb he hx hu) c]
  exact bounds ((cb he hx hu).sub c) (fun u => local_bound hx hu (small he u))

theorem coefficients (he : |e| ≤ 1) :
    Tendsto (fun x => advance x e / x) (𝓝[>] (0:ℝ)) (𝓝 3) ∧
    Tendsto (fun x => (advance x e - 3*x) / x^2) (𝓝[>] (0:ℝ)) (𝓝 (correction e)) :=
  limits (f:=fun x => advance x e) (fun _ hx hu => integral_bound he hx.le hu)

theorem four_error (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) (a : ℝ) :
    |four x e a - advance x e| ≤ 512*x^3 :=
  comparison a he hx hu (integral_bound he hx hu)

end
end R2D210.Orbit
