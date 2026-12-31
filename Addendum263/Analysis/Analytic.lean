import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Geometry Before Observation: the real-valued identities

The multiplicity is normalized at its central value. The width is the
specific spacing of Figure 1. Figure 3A has a different fixed-area ruler.
The intensity theorems assume the coherent two-contribution representation.
-/

open Filter Real
open scoped Topology Nat
noncomputable section
namespace R2D.Geometry.Analytic

/-! ## Figure 1. The peak-normalized area -/

/-- Total count divided by peak height, with spacing 1 / √m. -/
def rowArea (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (2 * m + 1), ((2 * m).choose k : ℝ)) /
  (Real.sqrt m * ((2 * m).choose m : ℝ))

theorem rowArea_formula (m : ℕ) :
    rowArea m = 4 ^ m / (Real.sqrt m * ((2 * m).choose m : ℝ)) := by
  unfold rowArea
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  norm_num

theorem rowArea_squared (m : ℕ) :
    rowArea m ^ 2 = (4 : ℝ) ^ (2 * m) / (m * ((2 * m).choose m : ℝ) ^ 2) := by
  rw [rowArea_formula, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
    ← pow_mul, Nat.mul_comm m 2]

theorem four_place_area : rowArea 2 ^ 2 = 32 / 9 := by
  rw [rowArea_squared]
  norm_num [Nat.choose]

theorem wallis_scaling {m : ℕ} (hm : 0 < m) :
    rowArea m ^ 2 = (2 + 1 / (m : ℝ)) * Real.Wallis.W m := by
  have peak : ((2*m).choose m : ℝ) * (m ! : ℝ) * (m ! : ℝ) = ((2*m)! : ℝ) := by
    exact_mod_cast (show (2*m).choose m * m ! * m ! = (2*m)! by
      simpa [two_mul] using Nat.add_choose_mul_factorial_mul_factorial m m)
  have p : 0 < ((2*m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have f : 0 < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have powers : (4 : ℝ) ^ (2*m) = 2 ^ (4*m) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (2*m) = 4*m by omega]
  rw [rowArea_squared, powers, Real.Wallis.W_eq_factorial_ratio, ← peak]
  have mpos : 0 < (m : ℝ) := by exact_mod_cast hm
  field_simp
  ring

/-- This limit uses the finite Wallis identity. No interchange of integral
and limit, nor any assumed distribution of observed frequencies, is needed. -/
theorem count_limit : Tendsto (fun m => rowArea m ^ 2) atTop (𝓝 π) := by
  have h : Tendsto (fun m : ℕ => 2 + 1 / (m : ℝ)) atTop (𝓝 (2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hw := h.mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [show (2 : ℝ) * (π / 2) = π by ring] at hw
  exact hw.congr' ((eventually_gt_atTop 0).mono fun _ hm => (wallis_scaling hm).symm)

def bell (x : ℝ) : ℝ := Real.exp (-(x^2))

theorem bell_area : (∫ x : ℝ, bell x) = √π := by
  simpa [bell] using integral_gaussian 1

theorem bell_area_squared : (∫ x : ℝ, bell x) ^ 2 = π := by
  rw [bell_area, Real.sq_sqrt Real.pi_pos.le]

/-- The independently computed real integral agrees with the count limit. -/
theorem limit_matches_bell :
    Tendsto (fun m => rowArea m ^ 2) atTop (𝓝 ((∫ x : ℝ, bell x) ^ 2)) := by
  rw [bell_area_squared]
  exact count_limit

/-! ## Figures 2 and 3A. Contours, thresholds and ruler -/

theorem bell_product (x y : ℝ) : bell x * bell y = Real.exp (-(x^2 + y^2)) := by
  rw [bell, bell, ← Real.exp_add, neg_add]

theorem equal_contours (x y u v : ℝ) :
    bell x * bell y = bell u * bell v ↔ x^2 + y^2 = u^2 + v^2 := by
  rw [bell_product, bell_product, Real.exp_eq_exp, neg_inj]

theorem threshold_disk (x y : ℝ) :
    1 / Real.exp 1 ≤ bell x * bell y ↔ x^2 + y^2 ≤ 1 := by
  rw [bell_product, one_div, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]

theorem threshold_bracket : (271 : ℝ) / 100 ≤ Real.exp 1 ∧ Real.exp 1 ≤ 272 / 100 := by
  constructor
  · exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  · exact le_trans Real.exp_one_lt_d9.le (by norm_num)

/-- If the two rational tests in the integer grid certificate agree at a site,
the same verdict holds for the actual base of natural logarithms.
Set A to the product of rising factorials, B to the product of falling ones. -/
theorem threshold_of_agreement (A B : ℕ)
    (h : A * 100 ≤ B * 271 ↔ A * 100 ≤ B * 272) :
    ((A : ℝ) ≤ B * Real.exp 1 ↔ A * 100 ≤ B * 271) := by
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have scale (k : ℕ) : ((A : ℝ) ≤ B * ((k : ℝ) / 100) ↔ A * 100 ≤ B * k) := by
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0:ℝ) < 100)]
    norm_cast
  constructor
  · intro hreal
    refine h.mpr ((scale 272).mp (hreal.trans ?_))
    push_cast
    exact mul_le_mul_of_nonneg_left threshold_bracket.2 hB
  · intro hlower
    apply (scale 271).mpr hlower |>.trans
    push_cast
    exact mul_le_mul_of_nonneg_left threshold_bracket.1 hB

def ruler (A : ℝ) (n : ℕ) : ℝ := Real.sqrt (A / n)

theorem cell_partition {A : ℝ} {n : ℕ} (hA : 0 ≤ A) (hn : 0 < n) :
    n * ruler A n ^ 2 = A := by
  rw [ruler, Real.sq_sqrt (by positivity)]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

theorem ruler_decreases {A : ℝ} {n m : ℕ} (ha : 0 < A) (hn : 0 < n) (h : n < m) :
    ruler A m < ruler A n :=
  Real.sqrt_lt_sqrt (by positivity)
    (div_lt_div_of_pos_left ha (by positivity) (by exact_mod_cast h))

theorem ruler_limit (A : ℝ) : Tendsto (ruler A) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := A)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt

/-! ## Figure 5. The coherent two-contribution intensity -/

def intensity (a b δ : ℝ) : ℝ := a^2 + b^2 + 2 * a * b * Real.cos δ

theorem coherent_sum (a b α β : ℝ) :
    (a * Real.cos α + b * Real.cos β)^2 + (a * Real.sin α + b * Real.sin β)^2 =
    intensity a b (β - α) := by
  rw [intensity, Real.cos_sub]
  linear_combination a^2 * Real.sin_sq_add_cos_sq α + b^2 * Real.sin_sq_add_cos_sq β

theorem intensity_nonnegative (a b δ : ℝ) : 0 ≤ intensity a b δ := by
  simpa [zero_add, sub_zero] using
    (show 0 ≤ intensity a b (δ - 0) from
      (coherent_sum a b 0 δ) ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem phase_reversal (a b δ : ℝ) :
    intensity a b (δ + π) = a^2 + b^2 - 2 * a * b * Real.cos δ := by
  rw [intensity, Real.cos_add_pi]
  ring

theorem complementary_intensities (a b δ : ℝ) :
    intensity a b δ + intensity a b (δ + π) = 2 * (a^2 + b^2) := by
  rw [phase_reversal, intensity]
  ring

theorem constructive (a b : ℝ) : intensity a b 0 = (a + b)^2 := by
  rw [intensity, Real.cos_zero]
  ring

theorem destructive (a b : ℝ) : intensity a b π = (a - b)^2 := by
  rw [intensity, Real.cos_pi]
  ring

/-- An intensity alone does not distinguish a relative phase from its negative. -/
theorem opposite_phases (a b δ : ℝ) : intensity a b (-δ) = intensity a b δ := by
  simp only [intensity, Real.cos_neg]

end R2D.Geometry.Analytic
end
