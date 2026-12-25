import R2D210.Mean
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

/-! # A numerical enclosure for Mercury

The decimals below specify nominal input data. All interval endpoints
are rational. The period uses the nominal Kepler clock, even when the
advance is evaluated with the full spherical integral.
-/
namespace R2D210.Mercury
open Real
noncomputable section
set_option autoImplicit false

def a : ℝ := 0.38709927 * 149597870700
def e : ℝ := 0.20563593
def mu : ℝ := 132712440041279419000
def c : ℝ := 299792458
def p : ℝ := a * (1-e^2)
def x : ℝ := mu / (c^2*p)
def period : ℝ := 2*π*√(a^3 / mu) / 86400
def century (y : ℝ) : ℝ := 1296000*y*36525/period

theorem eccentricity : 0 < e ∧ e < 1 := by norm_num [e]

theorem turning_size : p = 55460469129.3041150299473494830539 := by
  norm_num [p,a,e]

theorem x_bounds :
    0.00000002662482055582186 < x ∧ x < 0.00000002662482055582187 := by
  norm_num [x,mu,c,turning_size]

theorem domain : 0 < x ∧ x ≤ 1/16 := by
  constructor
  · exact lt_trans (by norm_num) x_bounds.1
  · exact le_trans x_bounds.2.le (by norm_num)

theorem time_root :
    1209666.989734710087762 < √(a^3 / mu) ∧
    √(a^3 / mu) < 1209666.989734710087763 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num [a,mu]
  · rw [Real.sqrt_lt (by norm_num [a,mu]) (by norm_num)]
    norm_num [a,mu]

theorem period_bounds :
    87.9694659314964130 < period ∧ period < 87.9694659314964131 := by
  have w := time_root
  unfold period
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 86400)]
    refine lt_trans ?_ (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left Real.pi_gt_d20 (by norm_num : (0:ℝ) < 2))
      (lt_trans (by norm_num) w.1))
    refine lt_trans ?_ (mul_lt_mul_of_pos_left w.1 (by norm_num))
    norm_num
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 86400)]
    refine lt_trans (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left Real.pi_lt_d20 (by norm_num : (0:ℝ) < 2))
      (lt_trans (by norm_num) w.1)) ?_
    refine lt_trans (mul_lt_mul_of_pos_left w.2 (by norm_num)) ?_
    norm_num

theorem per_return :
    0.1035173023210354 < 1296000*(3*x) ∧ 1296000*(3*x) < 0.1035173023210355 := by
  norm_num [x,mu,c,turning_size]

theorem century_bounds {l u y : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h₁ : l*87.9694659314964131 < 1296000*y*36525)
    (h₂ : 1296000*y*36525 < u*87.9694659314964130) :
    l < century y ∧ century y < u := by
  have hp : 0 < period := lt_trans (by norm_num) period_bounds.1
  unfold century
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨lt_trans (mul_lt_mul_of_pos_left period_bounds.2 hl) h₁,
    lt_trans h₂ (mul_lt_mul_of_pos_left period_bounds.1 hu)⟩

theorem leading :
    42.98047540973 < century (3*x) ∧ century (3*x) < 42.98047540974 := by
  apply century_bounds <;> norm_num [x,mu,c,turning_size]

theorem full {y : ℝ} (hy : 0 ≤ y - (3*x + Mean.correction e*x^2) ∧
    y - (3*x + Mean.correction e*x^2) ≤ 512*x^3) :
    42.98048057139 < century y ∧ century y < 42.98048057140 := by
  apply century_bounds (by norm_num) (by norm_num)
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp hy.1) (by norm_num)) (by norm_num))
    norm_num [x,mu,c,turning_size,Mean.correction,e]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hy.2) (by norm_num)) (by norm_num)) ?_
    norm_num [x,mu,c,turning_size,Mean.correction,e]

theorem flat_radial :
    28.65365027315 < century (2*x) ∧ century (2*x) < 28.65365027316 := by
  apply century_bounds <;> norm_num [x,mu,c,turning_size]

theorem support_only :
    21.49023770486 < century (3*x/2) ∧ century (3*x/2) < 21.49023770487 := by
  apply century_bounds <;> norm_num [x,mu,c,turning_size]

end
end R2D210.Mercury
