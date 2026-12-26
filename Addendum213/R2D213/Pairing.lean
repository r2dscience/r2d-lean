import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# What the paired comparison preserves

The two copies range over the full Cartesian product. Indices are the
occupancy labels 0 through N. A signed difference is the second label
minus the first. No claim about a temporal sampling procedure is used.
-/

namespace R2D213.Pairing

open Finset

noncomputable section

/-- Weight of all pairs with signed displacement r. -/
def bin (N : ℕ) (f : ℕ → ℕ → ℝ) (r : ℤ) : ℝ :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), if (j : ℤ) - i = r then f i j else 0

/-- Two copies with the same weights and all cross-combinations allowed. -/
def D (N : ℕ) (p : ℕ → ℝ) (r : ℤ) : ℝ :=
  bin N (fun i j => p i * p j) r

theorem bin_total (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ r ∈ Icc (-(N : ℤ)) N, bin N f r =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), f i j := by
  unfold bin
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_ite_eq, if_pos]
  rw [mem_Icc]
  rw [mem_range] at hi hj
  omega

theorem bin_swap (N : ℕ) (f : ℕ → ℕ → ℝ) (r : ℤ) :
    bin N f (-r) = bin N (fun i j => f j i) r := by
  unfold bin
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  have he : ((j : ℤ) - i = -r) ↔ ((i : ℤ) - j = r) := by omega
  simp only [he]

theorem bin_zero (N : ℕ) (f : ℕ → ℕ → ℝ) :
    bin N f 0 = ∑ i ∈ range (N+1), f i i := by
  apply sum_congr rfl
  intro i hi
  simp only [sub_eq_zero, Int.ofNat_inj, sum_ite_eq', if_pos hi]

theorem outside (N : ℕ) (p : ℕ → ℝ) (r : ℤ)
    (h : r ∉ Icc (-(N : ℤ)) N) : D N p r = 0 := by
  rw [mem_Icc] at h
  unfold D bin
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hi hj
  exact if_neg (by omega)

theorem nonneg (N : ℕ) (p : ℕ → ℝ) (r : ℤ)
    (hp : ∀ i ∈ range (N+1), 0 ≤ p i) : 0 ≤ D N p r := by
  unfold D bin
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  split
  · exact mul_nonneg (hp i hi) (hp j hj)
  · exact le_rfl

/-- The signed bins partition the product of the two copies. -/
theorem total_raw (N : ℕ) (p : ℕ → ℝ) :
    ∑ r ∈ Icc (-(N : ℤ)) N, D N p r = (∑ i ∈ range (N+1), p i)^2 := by
  unfold D
  rw [bin_total, pow_two, sum_mul_sum]

theorem total (N : ℕ) (p : ℕ → ℝ) (h : ∑ i ∈ range (N+1), p i = 1) :
    ∑ r ∈ Icc (-(N : ℤ)) N, D N p r = 1 := by
  rw [total_raw, h, one_pow]

theorem symmetry (N : ℕ) (p : ℕ → ℝ) (r : ℤ) :
    D N p (-r) = D N p r := by
  unfold D
  rw [bin_swap]
  exact congrArg (fun f => bin N f r) (funext fun i => funext fun j => mul_comm (p j) (p i))

/-- Agreement concerns the occupied class, not the identities of its members. -/
theorem zero (N : ℕ) (p : ℕ → ℝ) :
    D N p 0 = ∑ i ∈ range (N+1), p i ^ 2 := by
  unfold D
  rw [bin_zero]
  simp only [pow_two]

theorem zero_pos (N : ℕ) (p : ℕ → ℝ) (h : ∑ i ∈ range (N+1), p i = 1) :
    0 < D N p 0 := by
  rw [zero]
  apply sum_pos' (fun i _ => sq_nonneg (p i))
  by_contra! hn
  have hs : ∑ i ∈ range (N+1), p i = 0 := by
    apply sum_eq_zero
    intro i hi
    by_contra hne
    exact (not_lt_of_ge (hn i hi)) (sq_pos_of_ne_zero hne)
  exact zero_ne_one (hs.symm.trans h)

/-- A fixed first label can meet at most one second label in a fixed bin. -/
theorem row_bound (N : ℕ) (p : ℕ → ℝ) (r : ℤ) :
    bin N (fun i _ => p i ^ 2) r ≤ D N p 0 := by
  rw [zero]
  apply sum_le_sum
  intro i _
  by_cases h : ∃ j ∈ range (N+1), (j : ℤ) - i = r
  · obtain ⟨j, hj, he⟩ := h
    rw [sum_eq_single_of_mem j hj]
    · simp [he]
    intro k _ hk
    exact if_neg (by omega)
  push_neg at h
  rw [sum_eq_zero (fun j hj => if_neg (h j hj))]
  exact sq_nonneg _

theorem col_bound (N : ℕ) (p : ℕ → ℝ) (r : ℤ) :
    bin N (fun _ j => p j ^ 2) r ≤ D N p 0 := by
  simpa only [bin_swap] using row_bound N p (-r)

/-- The peak comparison holds before normalization. -/
theorem peak (N : ℕ) (p : ℕ → ℝ) (r : ℤ) : D N p r ≤ D N p 0 := by
  have h : D N p r + D N p r ≤
      bin N (fun i _ => p i ^ 2) r + bin N (fun _ j => p j ^ 2) r := by
    unfold D bin
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hm : (j : ℤ) - i = r
    · simp only [if_pos hm]
      nlinarith [sq_nonneg (p i - p j)]
    simp only [if_neg hm, le_refl]
  linarith [row_bound N p r, col_bound N p r]

/-- Sum of the peak-normalized heights, before inserting the imbalance unit. -/
theorem area (N : ℕ) (p : ℕ → ℝ) (h : ∑ i ∈ range (N+1), p i = 1) :
    ∑ r ∈ Icc (-(N : ℤ)) N, D N p r / D N p 0 = 1 / D N p 0 := by
  rw [← sum_div, total N p h]

/-- Merge labels a and b at the receiving boundary. Label b now has weight zero. -/
def merge (p : ℕ → ℝ) (a b i : ℕ) : ℝ :=
  if i = a then p a + p b else if i = b then 0 else p i

theorem merge_total (N : ℕ) (p : ℕ → ℝ) (a b : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) :
    ∑ i ∈ range (N+1), merge p a b i = ∑ i ∈ range (N+1), p i := by
  have hf : ∀ i, merge p a b i =
      p i + (if i = a then p b else 0) - (if i = b then p b else 0) := by
    intro i
    by_cases hi : i = a
    · simp [hi, merge, hab]
    by_cases hj : i = b
    · simp [hj, merge, hab.symm]
    simp [merge, hi, hj]
  have ha' : a ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' : b ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le hb)
  simp only [hf, sum_sub_distrib, sum_add_distrib, sum_ite_eq', if_pos ha', if_pos hb']
  ring

/-- The newly equal ordered pairs are exactly the two cross terms. -/
theorem merge_zero (N : ℕ) (p : ℕ → ℝ) (a b : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) :
    D N (merge p a b) 0 = D N p 0 + 2 * p a * p b := by
  have hf : ∀ i, (merge p a b i)^2 =
      (p i)^2 + (if i = a then (p b)^2 + 2 * p a * p b else 0) -
        (if i = b then (p b)^2 else 0) := by
    intro i
    by_cases hi : i = a
    · simp [hi, merge, hab]
      ring
    by_cases hj : i = b
    · simp [hj, merge, hab.symm]
    simp [merge, hi, hj]
  have ha' : a ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le ha)
  have hb' : b ∈ range (N+1) := mem_range.mpr (Nat.lt_succ_of_le hb)
  rw [zero, zero]
  simp only [hf, sum_sub_distrib, sum_add_distrib, sum_ite_eq', if_pos ha', if_pos hb']
  ring

theorem merge_strict (N : ℕ) (p : ℕ → ℝ) (a b : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) (pa : 0 < p a) (pb : 0 < p b) :
    D N p 0 < D N (merge p a b) 0 := by
  rw [merge_zero N p a b ha hb hab]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by norm_num) pa) pb)

/- Two positive occupancy profiles with the same full signed-difference record. -/
def first : ℕ → ℝ
  | 0 => 1/12
  | 1 => 5/12
  | 2 => 6/12
  | _ => 0

def second : ℕ → ℝ
  | 0 => 3/12
  | 1 => 7/12
  | 2 => 2/12
  | _ => 0

theorem normalized_pair :
    (∑ i ∈ range 3, first i) = 1 ∧ (∑ i ∈ range 3, second i) = 1 := by
  norm_num [sum_range_succ, first, second]

theorem distinct_even_reversed : first 0 ≠ second 0 ∧ first 0 ≠ second 2 := by
  norm_num [first, second]

theorem different_means :
    (∑ i ∈ range 3, (i : ℝ) * first i) = 17/12 ∧
    (∑ i ∈ range 3, (i : ℝ) * second i) = 11/12 := by
  norm_num [sum_range_succ, first, second]

theorem profile_bins :
    D 2 first 0 = 62/144 ∧ D 2 first 1 = 35/144 ∧ D 2 first 2 = 6/144 := by
  norm_num [D, bin, sum_range_succ, first]

theorem same_bins (r : ℤ) : D 2 first r = D 2 second r := by
  by_cases h : r ∈ Icc (-(2 : ℤ)) 2
  · rw [mem_Icc] at h
    have he : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [D, bin, sum_range_succ, first, second]
  rw [outside 2 first r h, outside 2 second r h]

example : D 2 (merge first 0 1) 0 = 1/2 := by
  rw [merge_zero 2 first 0 1 (by decide) (by decide) (by decide), profile_bins.1]
  norm_num [first]

example : ∑ r ∈ Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), D 2 second r / D 2 second 0 = 72/31 := by
  rw [area 2 second normalized_pair.2, ← same_bins 0, profile_bins.1]
  norm_num

end

end R2D213.Pairing
