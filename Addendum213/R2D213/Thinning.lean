import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A biased pair as a mixture of balanced pairs

The identities are polynomial in q and apply to every real q. Only their
probability interpretation needs the unit interval. The mixture is obtained
by taking the middle coefficient of the paired generating polynomial twice.
-/
namespace R2D213.Thinning
open Finset Polynomial
noncomputable section

/-- Weight at occupancy k in the factorized binary reference. -/
def weight (N : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

/-- Balanced agreement weight on two copies of N places. -/
def center (N : ℕ) : ℝ := ((2 * N).choose N : ℝ) / 4 ^ N

/-- Every weight is nonnegative on the unit interval. -/
theorem weight_nonneg (N : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (k : ℕ) :
    0 ≤ weight N q k := by
  have h : 0 ≤ 1 - q := sub_nonneg.mpr hq'
  unfold weight
  positivity

/-- The sum is one even at the endpoints. -/
theorem weight_sum (N : ℕ) (q : ℝ) :
    ∑ k ∈ range (N + 1), weight N q k = 1 := by
  calc
    _ = (q + (1 - q)) ^ N := by
      rw [add_pow]
      refine sum_congr rfl (fun k _ => ?_)
      unfold weight
      ring
    _ = 1 := by simp

/-- Marking one of the k+1 occupied places removes one place from the comparison. -/
theorem marked (N : ℕ) (q : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * weight (N + 1) q (k + 1) =
      ((N : ℝ) + 1) * q * weight N q k := by
  have h : ((N : ℝ) + 1) * N.choose k =
      ((N + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.succ_mul_choose_eq N k
  unfold weight
  rw [show N + 1 - (k + 1) = N - k by omega, pow_succ]
  linear_combination -(q * q ^ k * (1 - q) ^ (N - k)) * h

/-- Mean number of occupied places. -/
theorem mean (N : ℕ) (q : ℝ) :
    ∑ k ∈ range (N + 1), (k : ℝ) * weight N q k = N * q := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    simp_rw [marked]
    rw [← Finset.mul_sum, weight_sum, mul_one]

/-- Reciprocal moment without division by q, valid also for q = 0. -/
theorem reciprocal (N : ℕ) (q : ℝ) :
    ((N : ℝ) + 1) * q * (∑ k ∈ range (N + 1), weight N q k / ((k : ℝ) + 1)) =
      1 - (1 - q) ^ (N + 1) := by
  have h := weight_sum (N + 1) q
  rw [sum_range_succ'] at h
  have h0 : weight (N + 1) q 0 = (1 - q) ^ (N + 1) := by simp [weight]
  rw [h0] at h
  rw [← eq_sub_iff_add_eq.mpr h, Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [← mul_div_assoc, ← marked, mul_div_cancel_left₀ _ (by positivity)]

/-- The coefficient of a single generating polynomial records one occupancy. -/
theorem coeff_weight (N : ℕ) (q : ℝ) (k : ℕ) (hk : k ≤ N) :
    ((C q * X + C (1 - q)) ^ N).coeff k = weight N q k := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_natCast, mul_pow, ← C_pow,
    coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [if_pos rfl]
    unfold weight
    ring
  · intro j _ hj
    simp [Ne.symm hj]

/-- The second copy uses the complementary label. -/
theorem coeff_mirror (N : ℕ) (q : ℝ) (k : ℕ) (hk : k ≤ N) :
    ((C (1 - q) * X + C q) ^ N).coeff (N - k) = weight N q k := by
  have h := coeff_weight N (1 - q) (N - k) (Nat.sub_le _ _)
  rw [sub_sub_cancel] at h
  rw [h]
  unfold weight
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk, sub_sub_cancel]
  ring

/-- The middle coefficient of the product is the weight of agreement. -/
theorem coeff_agreement (N : ℕ) (q : ℝ) :
    (((C q * X + C (1 - q)) * (C (1 - q) * X + C q)) ^ N).coeff N =
      ∑ k ∈ range (N + 1), weight N q k ^ 2 := by
  have hanti := Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun (i j : ℕ) =>
      ((C q * X + C (1 - q)) ^ N).coeff i * ((C (1 - q) * X + C q) ^ N).coeff j) N
  rw [mul_pow, coeff_mul, hanti]
  refine sum_congr rfl (fun k hk => ?_)
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_weight N q k h, coeff_mirror N q k h, pow_two]

/-- The one-place polynomial separates a balanced pair from a fixed middle mark. -/
theorem pair_split (q : ℝ) :
    (C q * X + C (1 - q)) * (C (1 - q) * X + C q) =
    C (q * (1 - q)) * (X + 1) ^ 2 + C (1 - 4 * q * (1 - q)) * X := by
  simp only [map_sub, map_one, map_mul, map_ofNat]
  ring

/-- With j balanced places the other N−j places contribute one mark each. -/
theorem coeff_branch (N : ℕ) (q : ℝ) (j : ℕ) (hj : j ≤ N) :
    ((C (q * (1 - q)) * (X + 1) ^ 2) ^ j *
      (C (1 - 4 * q * (1 - q)) * X) ^ (N - j) * (N.choose j : ℝ[X])).coeff N =
      weight N (4 * q * (1 - q)) j * center j := by
  rw [coeff_mul_natCast, mul_pow, mul_pow, ← mul_assoc, coeff_mul_X_pow',
      if_pos (Nat.sub_le _ _), Nat.sub_sub_self hj, ← C_pow, ← C_pow,
      coeff_mul_C, coeff_C_mul, ← pow_mul, coeff_X_add_one_pow]
  unfold weight center
  rw [mul_assoc (4 : ℝ) q (1-q), mul_pow (4 : ℝ), mul_pow q]
  field_simp
  ring

/-- Exact thinning identity for the entire biased agreement weight. -/
theorem thinning (N : ℕ) (q : ℝ) :
    (∑ k ∈ range (N + 1), weight N q k ^ 2) =
      ∑ j ∈ range (N + 1), weight N (4 * q * (1 - q)) j * center j := by
  rw [← coeff_agreement, pair_split, add_pow, ← lcoeff_apply, map_sum]
  refine sum_congr rfl (fun j hj => ?_)
  rw [lcoeff_apply, coeff_branch N q j (Nat.le_of_lt_succ (mem_range.mp hj))]

-- A biased comparison of two places gives 59/128, by either calculation.
example : (∑ k ∈ range 3, weight 2 (1 / 4) k ^ 2) = 59 / 128 := by
  norm_num [sum_range_succ, weight, Nat.choose]

example : (∑ j ∈ range 3, weight 2 (3 / 4) j * center j) = 59 / 128 := by
  norm_num [sum_range_succ, weight, center, Nat.choose]

example : (∑ k ∈ range 4, weight 3 0 k ^ 2) = 1 := by
  norm_num [sum_range_succ, weight, Nat.choose]

end
end R2D213.Thinning
