import Analytic

/-!
# The moving-index profile and the threshold disk

We count an offset by its absolute value. Symmetry gives the same count on
the opposite side of the peak. The initial odd-sum and binomial telescope
arguments are adapted from Josh E. Baker's Addendum 198, R2D198.lean.
-/

open Filter Real Finset
open scoped Topology
noncomputable section
namespace R2D.Geometry.Profile

def peak (m : ℕ) := (2*m).choose m

def ratio (m k : ℕ) : ℝ := ((2*m).choose (m+k) : ℝ) / (peak m : ℝ)

def deficit (m k : ℕ) : ℝ := Real.log ((peak m : ℝ) / ((2*m).choose (m+k) : ℝ))

def offset (m k : ℕ) : ℝ := (k : ℝ) / Real.sqrt m

theorem peak_pos (m : ℕ) : 0 < peak m := by
  unfold peak
  apply Nat.choose_pos
  omega

theorem adjacent_multiplicity (m k : ℕ) :
    (2 * m).choose (k + 1) * (k + 1) = (2 * m).choose k * (2 * m - k) :=
  Nat.choose_succ_right_eq (2 * m) k

theorem odd_sum (k : ℕ) : (∑ j ∈ range k, (2 * (j : ℝ) + 1)) = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem binomial_ratio_step (m k : ℕ) (hk : k < m) :
    ((2*m).choose (m+k) : ℝ) / ((2*m).choose (m+k+1) : ℝ) =
      ((m:ℝ)+k+1)/((m:ℝ)-k) := by
  have h1 : 0 < (2*m).choose (m+k+1) := Nat.choose_pos (by omega)
  have h1r : (0:ℝ) < ((2*m).choose (m+k+1):ℝ) := by exact_mod_cast h1
  have h2 : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  apply (div_eq_div_iff h1r.ne' h2.ne').2
  have h := adjacent_multiplicity m (m+k)
  rw [show 2*m-(m+k)=m-k by omega] at h
  have hr : ((2*m).choose (m+k+1):ℝ)*((m:ℝ)+k+1) =
      ((2*m).choose (m+k):ℝ)*((m:ℝ)-k) := by
    have hr0 := congrArg (fun n : ℕ => (n:ℝ)) h
    push_cast [Nat.cast_sub (Nat.le_of_lt hk)] at hr0
    exact hr0
  linarith

theorem binomial_log_telescope (m k : ℕ) (hk : k ≤ m) :
    Real.log ((peak m:ℝ)/((2*m).choose (m+k):ℝ)) =
      ∑ j ∈ range k, Real.log (((m:ℝ)+j+1)/((m:ℝ)-j)) := by
  induction k with
  | zero => simp [peak, Real.log_div_self]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [sum_range_succ, ← ih (by omega), ← binomial_ratio_step m k hk']
    have hp : (peak m:ℝ) ≠ 0 := by exact_mod_cast (peak_pos m).ne'
    have h1 : ((2*m).choose (m+k):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m+k ≤ 2*m by omega)).ne'
    have h2 : ((2*m).choose (m+k+1):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m+k+1 ≤ 2*m by omega)).ne'
    rw [← Nat.add_assoc, Real.log_div hp h2, Real.log_div hp h1, Real.log_div h1 h2]
    ring

/-- Exact bounds, valid even when k depends on m. -/
theorem deficit_bounds (m k : ℕ) (hk : k < m) :
    (k : ℝ)^2 / ((m:ℝ) + k) ≤ deficit m k ∧
    deficit m k ≤ (k : ℝ)^2 / ((m:ℝ) - k) := by
  have hmk : (k:ℝ) < m := by exact_mod_cast hk
  rw [deficit, binomial_log_telescope m k hk.le, ← odd_sum, sum_div, sum_div]
  constructor
  · apply sum_le_sum
    intro i hi
    have hi' : (i:ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have hp : 0 < (m:ℝ) + i + 1 := by positivity
    have hq : 0 < (m:ℝ) - i := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
    have eq : 1 - (((m:ℝ)+i+1)/(m-i))⁻¹ = (2*i+1)/((m:ℝ)+i+1) := by
      field_simp
      ring
    rw [eq] at h
    exact (div_le_div_of_nonneg_left (by positivity) hp (by linarith)).trans h
  · apply sum_le_sum
    intro i hi
    have hi' : (i:ℝ) < k := by exact_mod_cast mem_range.mp hi
    have hp : 0 < (m:ℝ) + i + 1 := by positivity
    have hq : 0 < (m:ℝ) - i := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
    have eq : ((m:ℝ)+i+1)/(m-i) - 1 = (2*i+1)/((m:ℝ)-i) := by
      field_simp
      ring
    rw [eq] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))

theorem fraction_tends_zero (k : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x)) :
    Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 0) := by
  have h := hx.mul (Analytic.ruler_limit 1)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with m
  rw [offset, Analytic.ruler, Real.sqrt_div (by norm_num), Real.sqrt_one,
    div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]

theorem eventually_interior (k : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x)) :
    ∀ᶠ m in atTop, k m < m := by
  filter_upwards [(fraction_tends_zero k x hx).eventually_lt_const (by norm_num : (0:ℝ) < 1),
    eventually_gt_atTop (0:ℕ)] with m hk hm
  exact_mod_cast (div_lt_one (by exact_mod_cast hm : (0:ℝ) < m)).mp hk

theorem normalized_bounds {m k : ℕ} (h : k < m) :
    offset m k ^ 2 / (1 + (k:ℝ)/m) ≤ deficit m k ∧
    deficit m k ≤ offset m k ^ 2 / (1 - (k:ℝ)/m) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [offset, div_pow, Real.sq_sqrt (by positivity), ← div_self hm, ← add_div, ← sub_div,
    div_div_div_cancel_right₀ hm, div_div_div_cancel_right₀ hm]
  exact deficit_bounds m k h

theorem deficit_limit (k : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x)) :
    Tendsto (fun m => deficit m (k m)) atTop (𝓝 (x^2)) := by
  have h0 := fraction_tends_zero k x hx
  have ha := (hx.pow 2).div (h0.const_add 1) (by norm_num)
  have hb := (hx.pow 2).div (h0.const_sub 1) (by norm_num)
  rw [add_zero, div_one] at ha
  rw [sub_zero, div_one] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb ?_ ?_
  · exact (eventually_interior k x hx).mono fun _ h => (normalized_bounds h).1
  · exact (eventually_interior k x hx).mono fun _ h => (normalized_bounds h).2

/-- Moving lattice points are permitted. The offset count need not be constant. -/
theorem profile_limit (k : ℕ → ℕ) (x : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x)) :
    Tendsto (fun m => ratio m (k m)) atTop (𝓝 (Analytic.bell x)) := by
  refine (deficit_limit k x hx).neg.rexp.congr' ?_
  filter_upwards [eventually_interior k x hx] with m hm
  have hp : (0:ℝ) < (peak m : ℝ) := by exact_mod_cast peak_pos m
  have hq : (0:ℝ) < ((2*m).choose (m+k m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m + k m ≤ 2*m by omega)
  rw [deficit, Real.exp_neg, Real.exp_log (div_pos hp hq), inv_div, ratio]

theorem product_limit (k l : ℕ → ℕ) (x y : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x))
    (hy : Tendsto (fun m => offset m (l m)) atTop (𝓝 y)) :
    Tendsto (fun m => ratio m (k m) * ratio m (l m)) atTop
      (𝓝 (Real.exp (-(x^2 + y^2)))) := by
  rw [← Analytic.bell_product]
  exact (profile_limit k x hx).mul (profile_limit l y hy)

/-- Away from the circle, membership eventually agrees with the limiting disk.
The proof makes no classification claim at equality. -/
theorem eventually_disk (k l : ℕ → ℕ) (x y : ℝ)
    (hx : Tendsto (fun m => offset m (k m)) atTop (𝓝 x))
    (hy : Tendsto (fun m => offset m (l m)) atTop (𝓝 y))
    (off : x^2 + y^2 ≠ 1) :
    ∀ᶠ m in atTop, (1 / Real.exp 1 ≤ ratio m (k m) * ratio m (l m) ↔ x^2 + y^2 ≤ 1) := by
  have ht := product_limit k l x y hx hy
  rw [one_div, ← Real.exp_neg]
  rcases lt_or_gt_of_ne off with hi|ho
  · filter_upwards [ht.eventually_const_lt (Real.exp_lt_exp.mpr (neg_lt_neg hi))] with m hm
    exact iff_of_true hm.le hi.le
  · filter_upwards [ht.eventually_lt_const (Real.exp_lt_exp.mpr (neg_lt_neg ho))] with m hm
    exact iff_of_false (not_le_of_gt hm) (not_le_of_gt ho)

/-- Convert an arbitrary signed grid sequence to absolute imbalance. -/
theorem absolute_offset (k : ℕ → ℤ) (x : ℝ)
    (hx : Tendsto (fun m => (k m : ℝ) / Real.sqrt m) atTop (𝓝 x)) :
    Tendsto (fun m => offset m (k m).natAbs) atTop (𝓝 |x|) := by
  refine hx.abs.congr' ?_
  filter_upwards with m
  rw [offset, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_cast
  rw [← Int.natCast_natAbs, Int.cast_natCast]

theorem signed_profile_limit (k : ℕ → ℤ) (x : ℝ)
    (hx : Tendsto (fun m => (k m : ℝ) / Real.sqrt m) atTop (𝓝 x)) :
    Tendsto (fun m => ratio m (k m).natAbs) atTop (𝓝 (Analytic.bell x)) := by
  simpa only [Analytic.bell, sq_abs] using
    profile_limit (fun m => (k m).natAbs) |x| (absolute_offset k x hx)

theorem signed_eventually_disk (k l : ℕ → ℤ) (x y : ℝ)
    (hx : Tendsto (fun m => (k m : ℝ) / Real.sqrt m) atTop (𝓝 x))
    (hy : Tendsto (fun m => (l m : ℝ) / Real.sqrt m) atTop (𝓝 y))
    (off : x^2 + y^2 ≠ 1) :
    ∀ᶠ m in atTop, (1 / Real.exp 1 ≤ ratio m (k m).natAbs * ratio m (l m).natAbs ↔
      x^2 + y^2 ≤ 1) := by
  simpa only [sq_abs] using
    eventually_disk (fun m => (k m).natAbs) (fun m => (l m).natAbs) |x| |y|
      (absolute_offset k x hx) (absolute_offset l y hy) (by simpa only [sq_abs] using off)

end R2D.Geometry.Profile
end
