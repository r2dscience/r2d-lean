import R2D212.Clock
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-! ## A common radial mark and the time per angle
The constants x and K are held fixed. In (212.8), K is L_* times d.
The sign of the clock comparison needs only K > 0. -/
namespace R2D212.Shell
set_option autoImplicit false
open Real R2D212.Clock
noncomputable section

structure Band (x e : ℝ) : Prop where
  hx : 0 < x
  cap : x ≤ 1/16
  he : 0 < e
  ecc : e < 1

def P (q : ℝ) := q - q^3
def D (x q : ℝ) := 1 / √(1 - 6*x - 2*x*q)
def weight (x K q : ℝ) := K / ((1+q)^2 * (1-2*x*(1+q)))
def density (x a q : ℝ) := D x q + a * x * P q
def gain (x e : ℝ) := x * e * (1 - 2*e^2/3)
def angle (x e a t : ℝ) := elapsed e (density x a) t
def mark (e u : ℝ) := e * cos u

variable {x e K u : ℝ}

theorem mark_bounds (h : Band x e) (t : ℝ) :
    -1 < mark e t ∧ mark e t < 1 := by
  have hi : |mark e t| ≤ e := by
    rw [mark, abs_mul, abs_of_pos h.he]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_cos_le_one t) h.he.le
  exact abs_lt.mp (hi.trans_lt h.ecc)

theorem radicand (h : Band x e) (t : ℝ) : 0 < 1 - 6*x - 2*x*mark e t := by
  nlinarith [h.cap, h.hx, (mark_bounds h t).2]

theorem D_continuous (h : Band x e) : Continuous (along e (D x)) := by
  have hc : Continuous (mark e) := continuous_const.mul continuous_cos
  exact (continuous_const (y:=(1:ℝ))).div
    (continuous_sqrt.comp (continuous_const.sub (continuous_const.mul hc)))
    fun t => (sqrt_pos_of_pos (radicand h t)).ne'

theorem P_continuous (e : ℝ) : Continuous (along e P) := by
  have hc : Continuous (mark e) := continuous_const.mul continuous_cos
  exact hc.sub (hc.pow 3)

theorem local_ratio (h : Band x e) (a t : ℝ) :
    let q := mark e t
    let S := √(1 - 6*x - 2*x*q)
    (1 + a*x*P q*S)/S = density x a q := by
  dsimp only [D, density]
  rw [add_div, mul_div_cancel_right₀ _ (sqrt_pos_of_pos (radicand h t)).ne']

theorem same_mark (x a : ℝ) : density x a 0 = D x 0 := by
  simp [density, P]

theorem integrated_drift (e r : ℝ) :
    elapsed e P r = e*(1-e^2)*sin r + e^3*(sin r)^3/3 := by
  unfold elapsed along P
  simp only [mul_pow]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (continuous_const.mul continuous_cos) _ _)
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_cos.pow 3)) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_cos_pow_three, sin_zero]
  ring

theorem quarter_gain (x e : ℝ) : x * elapsed e P (π/2) = gain x e := by
  rw [integrated_drift, sin_pi_div_two, gain]
  ring

theorem gain_pos (h : Band x e) : 0 < gain x e := by
  exact mul_pos (mul_pos h.hx h.he) (by nlinarith [h.he, h.ecc])

theorem swept (h : Band x e) (a t : ℝ) :
    angle x e a t = elapsed e (D x) t + a * (x * elapsed e P t) := by
  have hc : Continuous (fun u => a*x * along e P u) := continuous_const.mul (P_continuous e)
  change (∫ u in (0:ℝ)..t, along e (D x) u + a*x * along e P u) = _
  rw [intervalIntegral.integral_add ((D_continuous h).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_const_mul, mul_assoc]
  rfl

/-- Proposition 212.1. The two turns and both signed passages. -/
theorem four_marks (h : Band x e) (a : ℝ) :
    angle x e a π = angle x e 0 π ∧
    angle x e a (2*π) = angle x e 0 (2*π) ∧
    angle x e a (π/2) - angle x e 0 (π/2) = a * gain x e ∧
    angle x e a (3*π/2) - angle x e 0 (3*π/2) = -(a * gain x e) := by
  have hs : sin (3*π/2) = -1 := by
    rw [show 3*π/2 = π/2 + π by ring, sin_add_pi, sin_pi_div_two]
  simp only [swept h, integrated_drift, sin_pi, sin_two_pi, sin_pi_div_two, hs, gain]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem denominator_pos (h : Band x e) {q : ℝ} (h1 : -1 < q) (h2 : q < 1) :
    0 < (1+q)^2 * (1-2*x*(1+q)) := by
  have hq : 0 < 1+q := by linarith
  exact mul_pos (pow_pos hq 2) (by nlinarith [h.hx, h.cap])

theorem weight_pos (h : Band x e) (hk : 0 < K) {q : ℝ} (hl : -1 < q) (hr : q < 1) :
    0 < weight x K q := div_pos hk (denominator_pos h hl hr)

/-- The denominator is strictly increasing on 0 < y < 2.
Bound the cubic divided difference by three times the linear one. -/
theorem denominator_order (h : Band x e) {y z : ℝ} (hy : 0 < y) (hyz : y < z) (hz : z < 2) :
    y^2 * (1-2*x*y) < z^2 * (1-2*x*z) := by
  have hz0 : 0 < z := hy.trans hyz
  have bound : y^2+y*z+z^2 < 4*(y+z) := by nlinarith
  have small : 2*x*(y^2+y*z+z^2) < y+z := by
    have hp := mul_lt_mul_of_pos_left bound h.hx
    nlinarith [mul_le_mul_of_nonneg_right h.cap (add_pos hy hz0).le]
  have pos := mul_pos (sub_pos.mpr hyz) (sub_pos.mpr small)
  linarith only [pos]

theorem weight_order (h : Band x e) (hk : 0 < K) {q r : ℝ}
    (hq : -1 < q) (hqr : q < r) (hr : r < 1) :
    weight x K r < weight x K q := by
  exact div_lt_div_of_pos_left hk (denominator_pos h hq (hqr.trans hr))
    (denominator_order h (by linarith) (by linarith) (by linarith))

theorem weight_continuous (h : Band x e) (K : ℝ) :
    Continuous (along e (weight x K)) := by
  have hc : Continuous (fun u => 1 + mark e u) :=
    continuous_const.add (continuous_const.mul continuous_cos)
  exact continuous_const.div ((hc.pow 2).mul
    (continuous_const.sub (continuous_const.mul hc)))
    fun u => (denominator_pos h (mark_bounds h u).1 (mark_bounds h u).2).ne'

end
end R2D212.Shell
