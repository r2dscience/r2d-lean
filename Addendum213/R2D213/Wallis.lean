import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Central

/-!
# Finite enclosures from balanced comparisons

The square of the scaled area is the upper endpoint. All statements about
the endpoints concern positive counts. Mathlib supplies the analytic
identification of the Wallis limit with π/2.
-/

open Filter
open scoped Topology Real

namespace R2D213.Wallis

noncomputable def upper (n : ℕ) : ℝ :=
  (16 : ℝ)^n / ((n : ℝ) * (Nat.choose (2*n) n : ℝ)^2)

noncomputable def lower (n : ℕ) : ℝ :=
  upper n * (1 - 1 / (4 * (n : ℝ)))

theorem upper_pos {n : ℕ} (hn : 0 < n) : 0 < upper n := by
  have hc : 0 < (Nat.choose (2*n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  unfold upper
  positivity

/-- Connect the squared area to the finite Wallis product. -/
theorem upper_eq_wallis {n : ℕ} (hn : 0 < n) :
    upper n = (2 + 1 / (n : ℝ)) * Real.Wallis.W n := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at hfac
  have hc : 0 < (Nat.choose (2*n) n : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [upper, Real.Wallis.W_eq_factorial_ratio, ← hfac, pow_mul, show (2 : ℝ)^4 = 16 by norm_num]
  push_cast
  field_simp
  ring

/-- The upper endpoint decreases with each extra binary distinction. -/
theorem upper_succ {n : ℕ} (hn : 0 < n) :
    upper (n+1) = upper n * (1 - 1 / (2*(n : ℝ)+1)^2) := by
  rw [upper_eq_wallis (Nat.succ_pos n), upper_eq_wallis hn, Real.Wallis.W_succ]
  push_cast
  field_simp
  ring

theorem lower_step {n : ℕ} (hn : 0 < n) :
    lower (n+1) - lower n = upper n / (4 * (n : ℝ) * (2*(n : ℝ)+1)^2) := by
  rw [lower, lower, upper_succ hn]
  push_cast
  field_simp
  ring

theorem width {n : ℕ} (hn : 0 < n) :
    upper n - lower n = upper n / (4 * (n : ℝ)) := by
  rw [lower]
  field_simp
  ring

theorem upper_strict {n : ℕ} (hn : 0 < n) : upper (n+1) < upper n := by
  rw [upper_succ hn]
  exact mul_lt_of_lt_one_right (upper_pos hn) (sub_lt_self _ (by positivity))

theorem lower_strict {n : ℕ} (hn : 0 < n) : lower n < lower (n+1) := by
  rw [← sub_pos, lower_step hn]
  exact div_pos (upper_pos hn) (by positivity)

theorem nested {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    lower n ≤ lower m ∧ upper m ≤ upper n := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ m hm ih =>
    exact ⟨ih.1.trans (lower_strict (hn.trans_le hm)).le,
      (upper_strict (hn.trans_le hm)).le.trans ih.2⟩

theorem width_bound {n : ℕ} (hn : 0 < n) :
    upper n - lower n ≤ 1 / (n : ℝ) := by
  have hu : upper n ≤ 4 := by
    have h := (nested (n := 1) (by decide) (show 1 ≤ n from hn)).2
    norm_num [show upper 1 = 4 by norm_num [upper, Nat.choose]] at h
    exact h
  rw [width hn]
  calc
    _ ≤ 4 / (4 * (n : ℝ)) := div_le_div_of_nonneg_right hu (by positivity)
    _ = _ := by field_simp

theorem upper_tendsto : Tendsto upper atTop (𝓝 π) := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := (h.const_add 2).mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [show (2 + 0 : ℝ) * (π / 2) = π by ring] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (upper_eq_wallis hn).symm

theorem lower_tendsto : Tendsto lower atTop (𝓝 π) := by
  have h : Tendsto (fun n : ℕ => 1 / (4 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have lim := upper_tendsto.mul (h.const_sub 1)
  rw [sub_zero, mul_one] at lim
  exact lim

theorem bounds {n : ℕ} (hn : 0 < n) : lower n ≤ π ∧ π ≤ upper n := by
  constructor
  · refine ge_of_tendsto lower_tendsto ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (nested hn hm).1
  · refine le_of_tendsto upper_tendsto ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (nested hn hm).2

theorem strict_bounds {n : ℕ} (hn : 0 < n) : lower n < π ∧ π < upper n :=
  ⟨(lower_strict hn).trans_le (bounds (Nat.succ_pos n)).1,
    (bounds (Nat.succ_pos n)).2.trans_lt (upper_strict hn)⟩

theorem unique_limit {x : ℝ} (hx : ∀ n : ℕ, 0 < n → lower n ≤ x ∧ x ≤ upper n) :
    x = π := by
  apply le_antisymm
  · refine ge_of_tendsto upper_tendsto ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hx n hn).2
  · refine le_of_tendsto lower_tendsto ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hx n hn).1

example : lower 1 = 3 ∧ upper 1 = 4 := by
  norm_num [lower, upper, Nat.choose]

example : lower 2 = 28 / 9 ∧ upper 2 = 32 / 9 := by
  norm_num [lower, upper, Nat.choose]

example : (28 : ℝ) / 9 < π ∧ π < 32 / 9 := by
  have h := strict_bounds (n := 2) (by decide)
  norm_num [lower, upper, Nat.choose] at h
  exact h

end R2D213.Wallis
