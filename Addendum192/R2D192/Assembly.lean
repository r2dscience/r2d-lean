import R2D192.Thresholds
import Mathlib.Data.Fintype.Card

/-!
# From every permitted threshold comparison to the enclosing count

The domain and its equal weights are held fixed. At each realization the
reference is the receiving answer at that very threshold. The proof sums
over the entire test domain before restricting to the changed answers.
-/

noncomputable section
namespace R2D192
open Real Finset

/-- The same receiving sign is used in both scores, including at unchanged tests. -/
def allTestResponse (J : ℝ → ℝ → ℝ) (q g : ℝ) (N w v : ℕ) : ℝ :=
  ∑ j ∈ Ico 1 N, stepWeight j *
    (J (q * mark v j) (g * mark v j) - J (q * mark w j) (g * mark v j))

theorem all_tests_response (J : ℝ → ℝ → ℝ) (q g : ℝ) {N w v : ℕ}
    (hw : 0 < w) (h : w ≤ v) (hv : v ≤ N) :
    allTestResponse J q g N w v =
      (J q g - J (-q) g) * log ((v : ℝ) / w) := by
  have sub : Ico w v ⊆ Ico 1 N := by
    intro j hj
    obtain ⟨a, b⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨le_trans hw a, b.trans_le hv⟩
  unfold allTestResponse
  rw [← sum_subset sub, ← width_ratio hw h, mul_sum]
  · refine sum_congr rfl ?_
    intro j hj
    rw [(changed_orientation hj).1, (changed_orientation hj).2, mul_one, mul_neg_one,
      mul_one, mul_comm]
  · intro j _ hj
    have eq : mark w j = mark v j := by
      by_contra ne
      exact hj (mem_Ico.mpr ((changed_iff h).mp ne))
    rw [eq, sub_self, mul_zero]

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- Width is the number of substitutes, including the given realization. -/
def width (X : ι → α) (i : ι) : ℕ := (substitutes X i).card

def readingEntropy (X : ι → α) : ℝ :=
  log (Fintype.card ι) - (∑ i, log (width X i)) / Fintype.card ι

def logLoss (X : ι → α) (Y : ι → β) : ℝ :=
  (∑ i, log ((width Y i : ℝ) / width X i)) / Fintype.card ι

def meanResponse (J : ℝ → ℝ → ℝ) (q g : ℝ) (X : ι → α) (Y : ι → β) : ℝ :=
  (∑ i, allTestResponse J q g (Fintype.card ι) (width X i) (width Y i)) /
    Fintype.card ι

theorem log_loss_entropy (X : ι → α) (f : α → β) :
    logLoss X (f ∘ X) = readingEntropy X - readingEntropy (f ∘ X) := by
  have eq : ∀ i, log ((width (f ∘ X) i : ℝ) / width X i) =
      log (width (f ∘ X) i) - log (width X i) := by
    intro i
    obtain ⟨hp, h⟩ := widths_increase X f i
    exact log_div (Nat.cast_pos.mpr (hp.trans_le h)).ne' (Nat.cast_pos.mpr hp).ne'
  unfold logLoss readingEntropy
  simp only [eq, sum_sub_distrib, sub_div]
  ring

theorem mean_response (J : ℝ → ℝ → ℝ) (q g : ℝ) (X : ι → α) (f : α → β) :
    meanResponse J q g X (f ∘ X) = (J q g - J (-q) g) * logLoss X (f ∘ X) := by
  unfold meanResponse logLoss
  rw [← mul_div_assoc, mul_sum]
  apply congrArg (fun z : ℝ => z / Fintype.card ι)
  refine sum_congr rfl ?_
  intro i _
  obtain ⟨hp, h⟩ := widths_increase X f i
  exact all_tests_response J q g hp h (substitutes (f ∘ X) i).card_le_univ

theorem square_mean (q g : ℝ) (X : ι → α) (f : α → β) :
    meanResponse (fun a b => (a+b)^2) q g X (f ∘ X) =
      4 * (q*g) * logLoss X (f ∘ X) := by
  rw [mean_response]
  ring

theorem log_loss_doubling [Nonempty ι] (X : ι → α) (f : α → β)
    (h : ∀ i, width (f ∘ X) i = 2 * width X i) :
    logLoss X (f ∘ X) = log 2 := by
  have size : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have ratio : ∀ i, (width (f ∘ X) i : ℝ) / width X i = 2 := by
    intro i
    have hp : (width X i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (widths_increase X f i).1).ne'
    rw [h, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hp]
  unfold logLoss
  simp only [ratio, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ size

theorem square_doubling [Nonempty ι] (q g : ℝ) (X : ι → α) (f : α → β)
    (h : ∀ i, width (f ∘ X) i = 2 * width X i) :
    meanResponse (fun a b => (a+b)^2) q g X (f ∘ X) = 4 * (q*g) * log 2 := by
  rw [square_mean, log_loss_doubling X f h]

end R2D192
