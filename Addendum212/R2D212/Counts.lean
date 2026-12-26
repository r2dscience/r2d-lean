import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The shell completion fraction and paired replacements, §§212.2 and 212.4.
Use integers for signed increments, even when the source and target are natural counts. -/
namespace R2D212.Counts
set_option autoImplicit false
open Finset
variable {ι : Type*}

noncomputable def fraction (T n W : ℕ) : ℝ := (T : ℝ) / (n * (W : ℝ))

theorem completion_fraction (T n W : ℕ) :
    ((T : ℝ)/W)/n = fraction T n W := by
  simp only [fraction, div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem fraction_in_range {T n W : ℕ} (hn : 0 < n) (hw : 0 < W)
    (h : T ≤ n * W) : fraction T n W ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw' : (0 : ℝ) < W := by exact_mod_cast hw
  unfold fraction
  refine ⟨div_nonneg (Nat.cast_nonneg _) (mul_pos hn' hw').le, ?_⟩
  rw [div_le_iff₀ (mul_pos hn' hw'), one_mul]
  exact_mod_cast h

theorem same_visible : fraction 8 4 4 = 1/2 ∧ fraction 12 4 4 = 3/4 := by
  norm_num [fraction]

def occurrences (s : Finset ι) (n f : ι → ℤ) := ∑ i ∈ s, (n i + f i)

def marks (s : Finset ι) (n f a b : ι → ℤ) := ∑ i ∈ s, (n i * a i + f i * b i)

theorem admissible {n f k : ℤ} :
    (0 ≤ n+k ∧ 0 ≤ f-k) ↔ -n ≤ k ∧ k ≤ f := by omega

theorem occurrences_unchanged (s : Finset ι) (n f k : ι → ℤ) :
    occurrences s (n+k) (f-k) = occurrences s n f := by
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem marks_change (s : Finset ι) (n f k a b : ι → ℤ) :
    marks s (n+k) (f-k) a b - marks s n f a b = ∑ i ∈ s, k i * (a i - b i) := by
  unfold marks
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem marks_loss (s : Finset ι) (n f k a b : ι → ℤ) :
    marks s n f a b - marks s (n+k) (f-k) a b = ∑ i ∈ s, k i * (b i - a i) := by
  rw [← neg_sub, marks_change, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem strict_iff (s : Finset ι) (n f k a b : ι → ℤ)
    (hk : ∀ i ∈ s, 0 ≤ k i) (hab : ∀ i ∈ s, a i ≤ b i) :
    marks s (n+k) (f-k) a b < marks s n f a b ↔ ∃ i ∈ s, 0 < k i ∧ a i < b i := by
  rw [← sub_pos, marks_loss]
  have hp : ∀ i ∈ s, 0 ≤ k i * (b i - a i) :=
    fun i hi => mul_nonneg (hk i hi) (sub_nonneg.mpr (hab i hi))
  constructor
  · intro h
    by_contra! hn
    have hz : (∑ i ∈ s, k i * (b i - a i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rcases (hk i hi).eq_or_lt with eq | lt
      · rw [← eq, zero_mul]
      · rw [(hab i hi).antisymm (hn i hi lt), sub_self, mul_zero]
    exact h.ne' hz
  · rintro ⟨i, hi, hki, hbi⟩
    exact sum_pos' hp ⟨i, hi, mul_pos hki (sub_pos.mpr hbi)⟩

theorem unchanged_iff (s : Finset ι) (n f k a b : ι → ℤ)
    (hk : ∀ i ∈ s, 0 ≤ k i) (hab : ∀ i ∈ s, a i ≤ b i) :
    marks s (n+k) (f-k) a b = marks s n f a b ↔ ∀ i ∈ s, k i = 0 ∨ a i = b i := by
  rw [← sub_eq_zero, marks_change, sum_eq_zero_iff_of_nonpos
    (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hk i hi) (sub_nonpos.mpr (hab i hi)))]
  simp only [mul_eq_zero, sub_eq_zero]

theorem ten_to_nine :
    let s : Finset Unit := {()}
    let n : Unit → ℤ := fun _ => 2
    let k : Unit → ℤ := fun _ => 1
    let b : Unit → ℤ := fun _ => 3
    occurrences s n n = 4 ∧ occurrences s (n+k) (n-k) = 4 ∧
      marks s n n n b = 10 ∧ marks s (n+k) (n-k) n b = 9 := by
  norm_num [occurrences, marks]

end R2D212.Counts
