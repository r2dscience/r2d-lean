import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Counting a comparison before assigning the score

A cell counts complete records, not a probability. Rows and columns are
positions. Their exceptional marks can move independently of the cell counts.
The two scores to be compared always have the same positive denominator
when the common margin and the number of positions are positive.
-/
noncomputable section
namespace R2D190.Pairs
open Finset

abbrev Table (k : ℕ) := Fin k → Fin k → ℕ

structure Balanced {k : ℕ} (M : Table k) (r : ℕ) : Prop where
  row : ∀ i, ∑ j, M i j = r
  col : ∀ j, ∑ i, M i j = r

structure Score (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  even : ∀ t, h (-t) = h t

variable {k r : ℕ} {M : Table k} {h : ℝ → ℝ}

theorem row_cast (H : Balanced M r) (i : Fin k) :
    ∑ j, (M i j : ℝ) = r := by exact_mod_cast H.row i

theorem col_cast (H : Balanced M r) (j : Fin k) :
    ∑ i, (M i j : ℝ) = r := by exact_mod_cast H.col j

theorem records (H : Balanced M r) :
    ∑ i, ∑ j, M i j = k * r := by simp [H.row]

/-- The four classes (both exceptional, row only, column only, neither). -/
def blocks (M : Table k) (i j : Fin k) (A B C D : ℝ) : ℝ :=
  ∑ u, ∑ v, (M u v : ℝ) *
    (if u = i then (if v = j then A else B) else (if v = j then C else D))

theorem block_count (H : Balanced M r) (i j : Fin k) (A B C D : ℝ) :
    blocks M i j A B C D =
      M i j * A + (r - (M i j : ℝ)) * B + (r - (M i j : ℝ)) * C +
      (k * (r : ℝ) - 2 * r + M i j) * D := by
  have decomp (u v : Fin k) :
      (M u v : ℝ) * (if u = i then (if v = j then A else B)
                       else (if v = j then C else D)) =
      M u v * D + (if u = i then M u v * (B-D) else 0) +
      (if v = j then M u v * (C-D) else 0) +
      (if u = i then (if v = j then M u v * (A-B-C+D) else 0) else 0) := by
    split_ifs <;> ring
  simp only [blocks, decomp, sum_add_distrib]
  have cut (u : Fin k) (f : Fin k → ℝ) :
      ∑ v, (if u = i then f v else 0) = if u = i then ∑ v, f v else 0 := by
    by_cases h' : u = i <;> simp [h']
  simp [cut, ← sum_mul, row_cast H, col_cast H]
  ring

/-- Signed triple or larger list. One mark is a, every other mark is −d. -/
def contrast (i : Fin k) (a d : ℝ) (u : Fin k) : ℝ := if u = i then a else -d

/-- The reference uses magnitudes when a and d are nonnegative. -/
def ruler (j : Fin k) (a d : ℝ) (v : Fin k) : ℝ := if v = j then a else d

def total (M : Table k) (h : ℝ → ℝ) (i j : Fin k) (a d s t : ℝ) : ℝ :=
  ∑ u, ∑ v, (M u v : ℝ) * h (s * contrast i a d u + t * ruler j a d v)

theorem total_blocks (M : Table k) (h : ℝ → ℝ) (i j : Fin k) (a d s t : ℝ) :
    total M h i j a d s t =
    blocks M i j (h (s*a+t*a)) (h (s*a+t*d)) (h (s*(-d)+t*a)) (h (s*(-d)+t*d)) := by
  unfold total blocks
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold contrast ruler
  split_ifs <;> rfl

def gap (M : Table k) (h : ℝ → ℝ) (i j : Fin k) (a d : ℝ) : ℝ :=
  total M h i j a d 1 1 - total M h i j a d (-1) 1

/-- The mixed pairs cancel. This holds before imposing a = (k − 1)d. -/
theorem gap_formula (H : Balanced M r) (S : Score h) (i j : Fin k) (a d : ℝ) :
    gap M h i j a d = M i j * h (2*a) -
      (k * (r : ℝ) - 2 * r + M i j) * h (2*d) := by
  rw [gap, total_blocks, total_blocks, block_count H, block_count H]
  simp only [one_mul, neg_one_mul, neg_neg, neg_add_cancel, S.zero,
    show a+a = 2*a by ring, show d+d = 2*d by ring,
    show -a+d = -(-d+a) by ring, S.even (-d+a),
    show d+a = a+d by ring]
  ring

theorem reference_reversal (M : Table k) (S : Score h) (i j : Fin k) (a d s t : ℝ) :
    total M h i j a d (-s) (-t) = total M h i j a d s t := by
  simp only [total, neg_mul, ← neg_add, S.even]

theorem pooled_signs (M : Table k) (S : Score h) (i j : Fin k) (a d : ℝ) :
    total M h i j a d 1 1 + total M h i j a d 1 (-1) =
    total M h i j a d (-1) 1 + total M h i j a d (-1) (-1) := by
  have e := reference_reversal M S i j a d 1 (-1)
  rw [neg_neg] at e
  rw [e, reference_reversal M S, add_comm]

end R2D190.Pairs
