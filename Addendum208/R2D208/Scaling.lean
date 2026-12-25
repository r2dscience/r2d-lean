import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Redistribution of the retained support count

The variable s is a positive dimensionless deficit. After the shell limit the
available area is 4πs. The retained fraction can still depend on s. The tests
below use only the support function and its large-threshold normalization.
-/

namespace R2D208.Scaling
noncomputable section
open Filter Finset
open scoped Topology Real
set_option autoImplicit false

def support (f : ℝ → ℝ) (s : ℝ) : ℝ := 4 * π * s * f s
def defect (f : ℝ → ℝ) (s : ℝ) : ℝ := support f (2*s) - 2*support f s

theorem factor (f : ℝ → ℝ) (s : ℝ) :
    defect f s = 8 * π * s * (f (2*s) - f s) := by
  unfold defect support
  ring

theorem doubling_iff (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    support f (2*s) = 2*support f s ↔ f (2*s) = f s := by
  rw [← sub_eq_zero, ← defect, factor, mul_eq_zero]
  simp [hs.ne', Real.pi_ne_zero, sub_eq_zero]

theorem accumulated (f : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∑ k ∈ range n, defect f (2^k*s) / (8*π*(2^k*s))) = f (2^n*s) - f s := by
  let a : ℕ → ℝ := fun k => f (2^k*s)
  have h (k : ℕ) : defect f (2^k*s) / (8*π*(2^k*s)) = a (k+1) - a k := by
    have he : (2:ℝ)^(k+1)*s = 2*(2^k*s) := by rw [pow_succ]; ring
    have hn : 8*π*(2^k*s) ≠ 0 := by positivity
    simp only [factor, a, he, mul_div_cancel_left₀ _ hn]
  simp_rw [h]
  rw [sum_range_sub]
  simp [a]

theorem dyadic_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (2:ℝ)^n * s) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hs

/-- A common limit fixes the calibration on any positive domain closed under doubling. -/
theorem calibration {f : ℝ → ℝ} {L : ℝ} (hlim : Tendsto f atTop (𝓝 L))
    {D : Set ℝ} (hpos : ∀ s ∈ D, 0 < s) (hclosed : ∀ s ∈ D, 2*s ∈ D) :
    (∀ s ∈ D, support f (2*s) = 2*support f s) ↔
    (∀ s ∈ D, support f s = 4*π*s*L) := by
  constructor
  · intro h s hs
    have iter (n : ℕ) : (2:ℝ)^n*s ∈ D ∧ f (2^n*s) = f s := by
      induction n with
      | zero => simpa using hs
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact ⟨hclosed _ ih.1, ((doubling_iff f (hpos _ ih.1)).mp (h _ ih.1)).trans ih.2⟩
    have lim : Tendsto (fun _ : ℕ => f s) atTop (𝓝 L) :=
      (hlim.comp (dyadic_tendsto (hpos _ hs))).congr' (Eventually.of_forall fun n => (iter n).2)
    have eq : f s = L := tendsto_nhds_unique tendsto_const_nhds lim
    rw [support, eq]
  · intro h s hs
    rw [h _ (hclosed _ hs), h _ hs]
    ring

theorem sqrt_grows : Tendsto (fun s : ℝ => √s) atTop atTop := by
  refine tendsto_atTop.2 fun b => (eventually_ge_atTop (b^2)).mono fun s hs => ?_
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hs))

theorem double_grows : Tendsto (fun s : ℝ => 2*s) atTop atTop :=
  (tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop (by norm_num : (0:ℝ) < 2)

def jump (f : ℝ → ℝ) (s : ℝ) := √s * (f (2*s) - f s)

theorem root_factor_pos : 0 < 1 - 1 / √2 := by
  have h : 1 < √2 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ)<2)
  exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < √2)).mpr (by simpa using h))

theorem normalized {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    defect f s / √s = 8*π*jump f s := by
  rw [factor, div_eq_iff (by positivity : √s ≠ 0)]
  unfold jump
  linear_combination -8 * π * (f (2*s) - f s) * Real.sq_sqrt hs.le

theorem jump_difference (f : ℝ → ℝ) (L : ℝ) (s : ℝ) :
    jump f s = (√(2*s) * (f (2*s) - L)) / √2 - √s * (f s - L) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold jump
  field_simp
  ring

theorem jump_forward {f : ℝ → ℝ} {L c : ℝ}
    (h : Tendsto (fun s => √s * (f s - L)) atTop (𝓝 c)) :
    Tendsto (jump f) atTop (𝓝 (c/√2-c)) := by
  have ha := ((h.comp double_grows).div_const (√2)).sub h
  exact ha.congr' (Eventually.of_forall fun s => (jump_difference f L s).symm)

/-- A uniform bound on every later doubling gives a quantitative bound at the
initial mark. The proof compares a shifted envelope along one dyadic sequence. -/
theorem tail_bound {g : ℝ → ℝ} {s B : ℝ} (hs : 0 < s)
    (hlim : Tendsto g atTop (𝓝 0))
    (h : ∀ t ≥ s, |jump g t| ≤ (1-1/√2)*B) :
    |√s * g s| ≤ B := by
  let z : ℝ → ℝ := fun t => |g t| - B / √t
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using hlim.abs.sub (sqrt_grows.const_div_atTop B)
  have step (t : ℝ) (ht : s ≤ t) : z t ≤ z (2*t) := by
    have ht' := hs.trans_le ht
    have ht0 : 0 < √t := by positivity
    have h1 := h t ht
    rw [jump, abs_mul, abs_of_pos ht0, abs_sub_comm] at h1
    have h2 : |g t - g (2*t)| ≤ B / √t - B / √(2*t) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply le_of_mul_le_mul_left _ ht0
      apply h1.trans
      exact le_of_eq (by field_simp; ring)
    have h3 := abs_add_le (g t - g (2*t)) (g (2*t))
    rw [sub_add_cancel] at h3
    unfold z
    linarith
  have along (n : ℕ) : s ≤ (2:ℝ)^n*s ∧ z s ≤ z (2^n*s) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact ⟨by linarith [ih.1], ih.2.trans (step _ ih.1)⟩
  have upper : z s ≤ 0 :=
    ge_of_tendsto (hz.comp (dyadic_tendsto hs)) (Eventually.of_forall fun n => (along n).2)
  have hs0 : 0 < √s := by positivity
  rw [abs_mul, abs_of_pos hs0, mul_comm]
  exact (le_div_iff₀ hs0).mp (sub_nonpos.mp upper)

theorem jump_zero {g : ℝ → ℝ} (hl : Tendsto g atTop (𝓝 0))
    (hj : Tendsto (jump g) atTop (𝓝 0)) :
    Tendsto (fun s => √s * g s) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' := mul_pos root_factor_pos (half_pos hε)
  obtain ⟨v,hv⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hj _ hε')
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop v] with s hs hvs
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (tail_bound hs hl (B := ε/2) ?_) (half_lt_self hε)
  intro t ht
  simpa [Real.dist_eq] using (hv t (hvs.trans ht)).le

def residual (f : ℝ → ℝ) (L c s : ℝ) := f s - L - c / √s

theorem residual_jump (f : ℝ → ℝ) (L c : ℝ) {s : ℝ} (hs : 0 < s) :
    jump (residual f L c) s = jump f s - (c/√2-c) := by
  unfold jump residual
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hx : √s ≠ 0 := by positivity
  field_simp
  ring

theorem jump_iff {f : ℝ → ℝ} {L : ℝ} (hl : Tendsto f atTop (𝓝 L)) (c : ℝ) :
    Tendsto (jump f) atTop (𝓝 (c/√2-c)) ↔
    Tendsto (fun s => √s * (f s - L)) atTop (𝓝 c) := by
  refine ⟨fun hj => ?_, jump_forward⟩
  have hl' : Tendsto (residual f L c) atTop (𝓝 0) := by
    simpa [residual] using (hl.sub_const L).sub (sqrt_grows.const_div_atTop c)
  have hj' := hj.sub_const (c/√2-c)
  rw [sub_self] at hj'
  have hr : Tendsto (jump (residual f L c)) atTop (𝓝 0) :=
    hj'.congr' ((eventually_gt_atTop 0).mono fun s hs => (residual_jump f L c hs).symm)
  have h0 := (jump_zero hl' hr).add_const c
  rw [zero_add] at h0
  apply h0.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  unfold residual
  rw [mul_sub, mul_div_cancel₀ _ (by positivity : √s ≠ 0), sub_add_cancel]

theorem coefficient (c : ℝ) :
    8*π*(c/√2-c) = 4*π*(√2-2)*c := by
  have h : c/√2 = √2*c/2 := by
    rw [div_eq_iff (by positivity : √2 ≠ 0)]
    linear_combination -c/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [h]
  ring

/-- The transfer of a signed leading coefficient works in both directions. -/
theorem transfer {f : ℝ → ℝ} {L : ℝ} (hl : Tendsto f atTop (𝓝 L)) (c : ℝ) :
    Tendsto (fun s => defect f s / √s) atTop (𝓝 (4*π*(√2-2)*c)) ↔
    Tendsto (fun s => √s * (f s - L)) atTop (𝓝 c) := by
  rw [← jump_iff hl c, ← coefficient c]
  constructor
  · intro h
    have hn : 8*π ≠ 0 := by positivity
    have h' := h.div_const (8*π)
    rw [mul_div_cancel_left₀ _ hn] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [normalized hs, mul_div_cancel_left₀ _ hn]
  · intro h
    exact (h.const_mul (8*π)).congr' ((eventually_gt_atTop 0).mono fun s hs =>
      (normalized hs f).symm)

theorem sharp_iff {f : ℝ → ℝ} {L : ℝ} (hl : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s => defect f s / √s) atTop (𝓝 0) ↔
    Tendsto (fun s => √s * (f s - L)) atTop (𝓝 0) := by
  simpa using transfer hl 0

/-- This retained fraction has the prescribed leading order but fails every
exact doubling test. -/
def drift (s : ℝ) : ℝ := 1 - 1/(2+s)

theorem drift_bounds {s : ℝ} (hs : 0 < s) : 0 < drift s ∧ drift s < 1 := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) (show (1:ℝ) < 2+s by linarith)
  unfold drift
  constructor
  · linarith
  · exact sub_lt_self _ (by positivity)

theorem drift_fails {s : ℝ} (hs : 0 < s) :
    2*support drift s < support drift (2*s) := by
  have h : drift s < drift (2*s) := by
    unfold drift
    exact sub_lt_sub_left
      (one_div_lt_one_div_of_lt (by positivity) (by linarith : 2+s < 2+2*s)) _
  have h' : 0 < defect drift s := by
    rw [factor]
    exact mul_pos (by positivity) (sub_pos.mpr h)
  exact sub_pos.mp h'

theorem drift_limit : Tendsto drift atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 2+s) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2 tendsto_id
  unfold drift
  simpa using (h.const_div_atTop 1).const_sub 1

theorem drift_sharp : Tendsto (fun s => defect drift s / √s) atTop (𝓝 0) := by
  apply (sharp_iff drift_limit).mpr
  have h : Tendsto (fun s : ℝ => √s / (2+s)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ sqrt_grows.inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop 0] with s hs using by positivity
    · filter_upwards [eventually_gt_atTop 0] with s hs
      change √s / (2+s) ≤ (√s)⁻¹
      rw [← Real.sqrt_div_self]
      exact div_le_div_of_nonneg_left (by positivity) hs (by linarith)
  have h' := h.neg
  rw [neg_zero] at h'
  exact h'.congr' (Eventually.of_forall fun s => by unfold drift; ring)

/-- Invariance under doubling alone can conceal variation within every octave. -/
def oscillation (s : ℝ) : ℝ := (3+Real.cos (2*π*Real.log s / Real.log 2))/4

theorem oscillation_bounds (s : ℝ) : 1/2 ≤ oscillation s ∧ oscillation s ≤ 1 := by
  unfold oscillation
  constructor
  · linarith [Real.neg_one_le_cos (2*π*Real.log s / Real.log 2)]
  · linarith [Real.cos_le_one (2*π*Real.log s / Real.log 2)]

theorem oscillation_doubles {s : ℝ} (hs : 0 < s) :
    support oscillation (2*s) = 2*support oscillation s := by
  apply (doubling_iff _ hs).mpr
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold oscillation
  rw [Real.log_mul (by norm_num) hs.ne',
    show 2*π*(Real.log 2+Real.log s)/Real.log 2 =
      2*π*Real.log s/Real.log 2 + 2*π by field_simp; ring,
    Real.cos_add_two_pi]

theorem oscillation_values : oscillation 1 = 1 ∧ oscillation (√2) = 1/2 := by
  have h : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold oscillation
  rw [Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2),
    show 2*π*(Real.log 2 / 2)/Real.log 2 = π by field_simp; ring,
    Real.cos_pi]
  norm_num

theorem oscillation_no_limit (L : ℝ) : ¬ Tendsto oscillation atTop (𝓝 L) := by
  intro h
  have hcal := (calibration h (D := Set.Ioi (0:ℝ)) (fun _ hs => hs)
    (fun s hs => mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < s from hs))).mp (fun _ hs => oscillation_doubles hs)
  have hel (s : ℝ) (hs : 0 < s) : oscillation s = L :=
    mul_left_cancel₀ (by positivity : 4*π*s ≠ 0) (hcal _ hs)
  linarith [hel 1 (by norm_num), hel (√2) (by positivity),
    oscillation_values.1, oscillation_values.2]

end
end R2D208.Scaling
