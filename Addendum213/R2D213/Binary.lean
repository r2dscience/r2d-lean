import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Binary occupancy and paired differences

All subsets of the specified finite comparison are admitted.  A reading keeps
only cardinality.  For a pair of readings, bin `m` records the signed difference
`i - j` shifted by `N`, so no truncation of a negative difference is involved.
These are finite counts, with no hypothesis about physical time samples.
-/
namespace R2D213.Binary
open Finset

/-- Replacing attached subsets by their size gives the binomial profile. -/
theorem occupancy {α : Type*} (s : Finset α) (k : ℕ) :
    #{a ∈ s.powerset | #a = k} = (#s).choose k := by
  rw [← powersetCard_eq_filter, card_powersetCard]

/-- The unweighted possible count, summed over all occupancy classes. -/
theorem total (N : ℕ) :
    ∑ k ∈ range (N + 1), N.choose k = 2 ^ N :=
  Nat.sum_range_choose N

/-- Count the two ways to mark one attachment step. -/
theorem adjacent (N k : ℕ) :
    N.choose (k + 1) * (k + 1) = N.choose k * (N - k) :=
  Nat.choose_succ_right_eq N k

/-- Knowing all adjacent ratios recovers the profile up to one common scale.
The equation on the final edge is used only when that edge exists. -/
theorem profile_from_ratios {N : ℕ} {w : ℕ → ℕ}
    (h : ∀ k < N, w (k + 1) * (k + 1) = w k * (N - k))
    {k : ℕ} (hk : k ≤ N) : w k = w 0 * N.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.mul_right_cancel (Nat.succ_pos k)
    rw [h k hk, ih (by omega), Nat.mul_assoc, Nat.mul_assoc, adjacent]

/-- The unique empty subset fixes the scale. -/
theorem profile_from_endpoint {N : ℕ} {w : ℕ → ℕ}
    (h0 : w 0 = 1)
    (h : ∀ k < N, w (k + 1) * (k + 1) = w k * (N - k))
    {k : ℕ} (hk : k ≤ N) : w k = N.choose k := by
  rw [profile_from_ratios h hk, h0, one_mul]

/-- Multiplicity at the shifted difference `m = N + i - j`, for two
independently admitted assignments to the same N labelled places. -/
def paired (N m : ℕ) : ℕ :=
  ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
    if i + (N - j) = m then N.choose i * N.choose j else 0

/-- The shift in the definition of `paired` represents the signed difference. -/
theorem shift {N j : ℕ} (hj : j ≤ N) (i m : ℕ) :
    i + (N - j) = m ↔ (i : ℤ) - j = (m : ℤ) - N := by omega

/-- Complement the second attached subset.  Its size becomes N − j,
and its multiplicity is unchanged. -/
theorem complement_second (N m : ℕ) :
    paired N m = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1),
      if i + j = m then N.choose i * N.choose j else 0 := by
  unfold paired
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sum_range_reflect
    (fun j => if i + j = m then N.choose i * N.choose j else 0) (N + 1)]
  refine sum_congr rfl (fun j hj => ?_)
  have h : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.choose_symm h]

/-- Sum one row of the square comparison, including the cases where
the prescribed diagonal misses the row. -/
theorem row (N m i : ℕ) :
    (∑ j ∈ range (N + 1), if i + j = m then N.choose i * N.choose j else 0) =
      if i ≤ m then N.choose i * N.choose (m - i) else 0 := by
  by_cases hi : i ≤ m
  · rw [if_pos hi, sum_eq_single (m - i)]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro h
      rw [mem_range] at h
      simp [Nat.choose_eq_zero_of_lt (show N < m - i by omega)]
  · rw [if_neg hi]
    exact sum_eq_zero fun j _ => if_neg (by omega)

/-- In every bin the double sum over compatible occupancy pairs equals
the count for `m` marks on `2*N` places. -/
theorem paired_eq_choose (N m : ℕ) :
    paired N m = (2 * N).choose m := by
  rw [complement_second]
  simp_rw [row]
  rw [two_mul, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => N.choose i * N.choose j)]
  rcases le_total N m with h | h
  · refine sum_subset_zero_on_sdiff (fun i hi => ?_) ?_ ?_
    · simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_sdiff, mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (show N < i by omega), zero_mul]
    · intro i hi
      rw [mem_range] at hi
      rw [if_pos (by omega)]
  · symm
    refine sum_subset_zero_on_sdiff (fun i hi => ?_) ?_ ?_
    · simp only [mem_range] at *
      omega
    · intro i hi
      simp only [mem_sdiff, mem_range] at hi
      rw [if_neg (by omega)]
    · intro i hi
      rw [mem_range] at hi
      rw [if_pos (by omega)]

/-- Agreement in occupancy requires only equal class labels. -/
theorem agreement (N : ℕ) :
    paired N N = ∑ k ∈ range (N + 1), N.choose k ^ 2 := by
  rw [complement_second]
  simp_rw [row]
  refine sum_congr rfl (fun k hk => ?_)
  have h : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [if_pos h, Nat.choose_symm h, pow_two]

/-- The central coefficient counts all pairs with equal occupancy. -/
theorem sum_squares (N : ℕ) :
    (∑ k ∈ range (N + 1), N.choose k ^ 2) = (2 * N).choose N := by
  rw [← agreement, paired_eq_choose]

/-- Every compatible pair is counted once over the whole difference axis. -/
theorem paired_total (N : ℕ) :
    ∑ m ∈ range (2 * N + 1), paired N m = 4 ^ N := by
  simp_rw [paired_eq_choose]
  rw [Nat.sum_range_choose, pow_mul]
  rfl

/-- No signed difference has a higher count than zero. -/
theorem peak (N m : ℕ) : paired N m ≤ paired N N := by
  rw [paired_eq_choose, paired_eq_choose]
  simpa using Nat.choose_le_middle m (2 * N)

/-- Exchanging the readings reflects the profile. -/
theorem reflect_bin {N m : ℕ} (h : m ≤ 2 * N) :
    paired N (2 * N - m) = paired N m := by
  rw [paired_eq_choose, paired_eq_choose, Nat.choose_symm h]

example : paired 2 2 = 6 := by decide
example : paired 4 3 = 56 ∧ paired 4 5 = 56 := by decide
example : paired 3 7 = 0 := by decide
example : (∑ k ∈ range 7, Nat.choose 6 k ^ 2) = 924 := by
  rw [show 7 = 6 + 1 by rfl, sum_squares]
  decide

end R2D213.Binary
