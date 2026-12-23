import R2D192.Background
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Substitution thresholds in an enclosing count

All widths refer to the same finite domain. The weights only express the
logarithmic width ratio. Reading an answer as a signed unit is an explicit
extra choice. A positive reference sign is held fixed throughout.
-/

noncomputable section
namespace R2D192
open Real Finset

variable {w v z j : ℕ}

/-- At a realized input, count all inputs that give the same reading. -/
def substitutes {ι α : Type*} [Fintype ι] [DecidableEq α] (X : ι → α) (i : ι) :=
  univ.filter (fun a => X a = X i)

theorem retained_inputs {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (X : ι → α) (f : α → β) (i : ι) :
    substitutes X i ⊆ substitutes (f ∘ X) i := by
  intro a ha
  simp only [substitutes, mem_filter, mem_univ, true_and, Function.comp_apply] at ha ⊢
  exact congrArg f ha

theorem widths_increase {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (X : ι → α) (f : α → β) (i : ι) :
    0 < (substitutes X i).card ∧
      (substitutes X i).card ≤ (substitutes (f ∘ X) i).card := by
  exact ⟨card_pos.mpr ⟨i, by simp [substitutes]⟩, card_le_card (retained_inputs X f i)⟩

/-- Is the width greater than j? -/
def mark (w j : ℕ) : ℝ := if j < w then 1 else -1

theorem changed_iff (h : w ≤ v) :
    mark w j ≠ mark v j ↔ w ≤ j ∧ j < v := by
  unfold mark
  split_ifs <;> norm_num <;> omega

theorem changed_orientation (hj : j ∈ Ico w v) :
    mark w j = -1 ∧ mark v j = 1 := by
  obtain ⟨hl, hr⟩ := mem_Ico.mp hj
  simp [mark, not_lt.mpr hl, hr]

theorem no_second_flip (h : w ≤ v) (h' : v ≤ z) (e : mark w j ≠ mark v j) :
    mark v j = mark z j := by
  have hl := ((changed_iff h).mp e).2
  simp [mark, hl, hl.trans_le h']

theorem chain_support (h : w ≤ v) (h' : v ≤ z) :
    Ico w v ∪ Ico v z = Ico w z ∧ Disjoint (Ico w v) (Ico v z) :=
  ⟨Ico_union_Ico_eq_Ico h h', Ico_disjoint_Ico_consecutive w v z⟩

def stepWeight (j : ℕ) : ℝ := log ((j+1 : ℕ) : ℝ) - log j

theorem positive_weight (hj : 0 < j) : 0 < stepWeight j := by
  unfold stepWeight
  exact sub_pos.mpr (log_lt_log (Nat.cast_pos.mpr hj) (by exact_mod_cast Nat.lt_succ_self j))

theorem crossed_weight (h : w ≤ v) :
    (∑ i ∈ Ico w v, stepWeight i) = log v - log w := by
  unfold stepWeight
  rw [sum_Ico_eq_sub _ h, sum_range_sub (fun n : ℕ => log (n : ℝ)),
    sum_range_sub (fun n : ℕ => log (n : ℝ))]
  ring

theorem width_ratio (hw : 0 < w) (h : w ≤ v) :
    (∑ i ∈ Ico w v, stepWeight i) = log ((v : ℝ) / w) := by
  rw [crossed_weight h, log_div (Nat.cast_pos.mpr (hw.trans_le h)).ne' (Nat.cast_pos.mpr hw).ne']

/-- The factor stays outside the logarithmic weight. -/
theorem signed_square_sum (q g : ℝ) (h : w ≤ v) :
    ∑ i ∈ Ico w v, stepWeight i *
      ((q*mark v i+g)^2 - (q*mark w i+g)^2) = 4*(q*g)*(log v - log w) := by
  rw [← crossed_weight h, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [(changed_orientation hi).1, (changed_orientation hi).2]
  ring

theorem mean_count {ι : Type*} [Fintype ι] (a b : ι → ℕ) (hs : ∀ i, a i ≤ b i) :
    (∑ i, ∑ j ∈ Ico (a i) (b i), stepWeight j) =
      (∑ i, log (b i)) - ∑ i, log (a i) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => crossed_weight (hs i)

/-- If the assigned score is monotone and product-additive at all integer
widths, its response per threshold weight is independent of the threshold. -/
theorem common_step {F : ℕ → ℝ} (score : Calibration.IsScore F)
    (r : ℕ → ℝ) (law : ∀ k : ℕ, 0 < k → F (k+1) - F k = r k * stepWeight k)
    (hj : 0 < j) : r j = F 2 / log 2 := by
  apply mul_right_cancel₀ (positive_weight hj).ne'
  rw [← law j hj, Calibration.score_log score (Nat.succ_pos j), Calibration.score_log score hj]
  unfold stepWeight
  ring

theorem one_full_step {F : ℕ → ℝ} (score : Calibration.IsScore F)
    (r : ℕ → ℝ) (law : ∀ k : ℕ, 0 < k → F (k+1) - F k = r k * stepWeight k)
    (hj : 0 < j) (full : r j = 4) (hw : 0 < w) : F w = 4 * log w := by
  rw [Calibration.score_log score hw, ← common_step score r law hj, full]


/-- The scale and the counting weights separate for every joint score. -/
theorem arbitrary_joint (J : ℝ → ℝ → ℝ) (q g : ℝ) (h : w ≤ v) :
    ∑ i ∈ Ico w v, stepWeight i *
      (J (q*mark v i) g - J (q*mark w i) g) =
      (J q g - J (-q) g)*(log v - log w) := by
  rw [← crossed_weight h, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [(changed_orientation hi).1, (changed_orientation hi).2, mul_one, mul_neg_one, mul_comm]

/-- A coarsening also aligns each of the original yes/no tests of
Addendum 189 with its receiving answer. Here 0 and 1 are the only values. -/
theorem binary_receiver (q g x y : ℝ) (hx : x = 0 ∨ x = 1)
    (hy : y = 0 ∨ y = 1) (h : y ≤ x) :
    ((q+g)*(1-2*y))^2 - (q*(1-2*x) + g*(1-2*y))^2 = 4*(q*g)*(x-y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith

end R2D192
