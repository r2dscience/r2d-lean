import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Static clock, common support and a small-excursion diagnostic

The exterior is an open ray. The physical circular recurrence and common
clock support enter as distinct hypotheses. The normalization at infinity
sets the integration constant. We use m = GM/c² throughout.
-/

namespace R2D210.Static
noncomputable section
open Filter Set Topology
set_option autoImplicit false

def total (m : ℝ) (N : ℝ → ℝ) (R : ℝ) : ℝ := (N R)^2 + 2*m/R

def support (R d H m : ℝ) : ℝ := (R^2 * d / H) / m

variable {m R R₀ n₀ : ℝ} {N : ℝ → ℝ}

theorem total_derivative (m : ℝ) (hr : 0 < R) (hd : DifferentiableAt ℝ N R) :
    HasDerivAt (total m N) (2*(R^2*N R*deriv N R-m)/R^2) R := by
  have h := (hasDerivAt_const R (2*m)).div (hasDerivAt_id' R) hr.ne'
  exact ((hd.hasDerivAt.pow 2).add h).congr_deriv (by norm_num; field_simp; ring)

theorem circular_iff (m : ℝ) (hr : 0 < R) (hd : DifferentiableAt ℝ N R) :
    R^2 * N R * deriv N R = m ↔ HasDerivAt (total m N) 0 R := by
  have h := total_derivative m hr hd
  constructor
  · intro hc
    exact h.congr_deriv (by rw [hc]; simp)
  · intro hz
    have h' := h.unique hz
    field_simp at h'
    linarith

/-- No radial coefficient is needed to determine the integration constant. -/
theorem integration (h₀ : 0 ≤ R₀) (hd : ∀ r, R₀ < r → DifferentiableAt ℝ N r)
    (hc : ∀ r, R₀ < r → r^2 * N r * deriv N r = m)
    (hinf : Tendsto N atTop (𝓝 n₀)) (hr : R₀ < R) :
    (N R)^2 = n₀^2 - 2*m/R := by
  have dz : ∀ r ∈ Ioi R₀, HasDerivAt (total m N) 0 r :=
    fun r h => (circular_iff m (h₀.trans_lt h) (hd r h)).mp (hc r h)
  have constant : ∀ r ∈ Ioi R₀, total m N r = total m N R :=
    fun r h => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (dz s hs).differentiableAt.differentiableWithinAt)
      (fun {_} hs => (dz _ hs).deriv) h hr
  have hi : Tendsto (fun r : ℝ => 2*m/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (total m N) atTop (𝓝 (n₀^2)) := by
    simpa only [total, add_zero] using (hinf.pow 2).add hi
  have hk : Tendsto (total m N) atTop (𝓝 (total m N R)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R₀] with r h
    exact (constant r h).symm
  exact eq_sub_iff_add_eq.mpr (tendsto_nhds_unique hk ht)

theorem normalized (h₀ : 0 ≤ R₀) (hd : ∀ r, R₀ < r → DifferentiableAt ℝ N r)
    (hc : ∀ r, R₀ < r → r^2 * N r * deriv N r = m)
    (hinf : Tendsto N atTop (𝓝 1)) (hr : R₀ < R) :
    (N R)^2 = 1 - 2*m/R := by
  simpa only [one_pow] using integration h₀ hd hc hinf hr

/-- A positive normalized clock also restricts the exterior range. -/
theorem exterior (hr : 0 < R) (hn : 0 < N R) (h : (N R)^2 = 1 - 2*m/R) :
    2*m < R ∧ N R = Real.sqrt (1 - 2*m/R) := by
  have hlt : 2*m/R < 1 := by nlinarith [sq_pos_of_pos hn]
  exact ⟨(div_lt_one hr).mp hlt, by rw [← h, Real.sqrt_sq hn.le]⟩

variable {n d H f b Q K x : ℝ}

theorem common_support (hn : 0 < n) (hh : 0 < H) (hm : 0 < m)
    (hc : R^2 * n * d = m) :
    support R d H m = 1 / (n*H) := by
  unfold support
  field_simp
  linear_combination H * hc

theorem conserved_iff (hn : 0 < n) (hh : 0 < H) (hm : 0 < m)
    (hc : R^2 * n * d = m) :
    support R d H m = 1 ↔ n*H = 1 := by
  rw [common_support hn hh hm hc, div_eq_iff (mul_pos hn hh).ne', one_mul, eq_comm]

/-- Here f is the compatible fraction on a shell and b its nonzero
limit at infinity, both in the same count calibration. -/
theorem fraction_iff (hn : 0 < n) (hh : 0 < H) (hb : 0 < b)
    (hq : Q = 1 / (n*H)) :
    f*Q = b ↔ n*H = f/b := by
  rw [hq, ← mul_div_assoc, mul_one, div_eq_iff (mul_pos hn hh).ne', eq_div_iff hb.ne',
    mul_comm b, eq_comm]

theorem fraction_reciprocal (hn : 0 < n) (hh : 0 < H) (hb : 0 < b)
    (hq : Q = 1 / (n*H)) (h : f*Q = b) :
    n*H = 1 ↔ f = b := by
  rw [(fraction_iff hn hh hb hq).mp h, div_eq_iff hb.ne', one_mul]

theorem diagnostic (hn : 0 < n) (hh : 0 < H) (hx : 0 < 1-6*x)
    (hq : Q = 1 / (n*H)) :
    K = n*H / Real.sqrt (1-6*x) ↔ Q*K*Real.sqrt (1-6*x) = 1 := by
  have hs := Real.sqrt_pos_of_pos hx
  rw [hq, eq_div_iff hs.ne', mul_assoc, div_mul_eq_mul_div, one_mul,
    div_eq_iff (mul_pos hn hh).ne', one_mul]

theorem read_fraction (hb : 0 < b)
    (h : f*Q = b) (hk : Q*K*Real.sqrt (1-6*x) = 1) :
    f/b = K*Real.sqrt (1-6*x) := by
  apply (div_eq_iff hb.ne').mpr
  rw [← h]
  have h' := congrArg (fun z => f*z) hk
  change f*(Q*K*Real.sqrt (1-6*x)) = f*1 at h'
  linear_combination -h'
end
end R2D210.Static
