import R2D192.Assembly
import Mathlib.Data.Finset.SDiff

/-!
# New substitutions and their logarithmic measure

A newly permitted ordered pair is a concrete change of classification.
Its contribution to the logarithmic measure cannot in general be assigned
a fixed weight independent of the enclosing classification.
-/

noncomputable section
namespace R2D192
open Finset Real

variable {ι α β δ : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [DecidableEq ι]

def added (X : ι → α) (Y : ι → β) (i : ι) :=
  substitutes Y i \ substitutes X i

theorem added_iff (X : ι → α) (Y : ι → β) (i j : ι) :
    j ∈ added X Y i ↔ Y j = Y i ∧ X j ≠ X i := by
  simp [added, substitutes]

theorem added_count (X : ι → α) (f : α → β) (i : ι) :
    (added X (f ∘ X) i).card = width (f ∘ X) i - width X i :=
  card_sdiff (retained_inputs X f i)

theorem added_chain (X : ι → α) (f : α → β) (h : β → δ) (i : ι) :
    added X (f ∘ X) i ∪ added (f ∘ X) (h ∘ f ∘ X) i =
      added X (h ∘ f ∘ X) i ∧
    Disjoint (added X (f ∘ X) i) (added (f ∘ X) (h ∘ f ∘ X) i) := by
  constructor
  · ext j
    rw [mem_union, added_iff, added_iff, added_iff]
    constructor
    · rintro (⟨same, diff⟩ | ⟨same, diff⟩)
      · exact ⟨congrArg h same, diff⟩
      · exact ⟨same, fun e => diff (congrArg f e)⟩
    · rintro ⟨same, diff⟩
      by_cases he : (f ∘ X) j = (f ∘ X) i
      · exact Or.inl ⟨he, diff⟩
      · exact Or.inr ⟨same, he⟩
  · apply disjoint_left.mpr
    intro j a b
    exact ((added_iff _ _ _ _).mp b).2 ((added_iff _ _ _ _).mp a).1

omit [DecidableEq ι] in
theorem log_chain (X : ι → α) (f : α → β) (h : β → δ) :
    logLoss X (h ∘ f ∘ X) = logLoss X (f ∘ X) + logLoss (f ∘ X) (h ∘ f ∘ X) := by
  rw [← Function.comp_assoc h f X, log_loss_entropy X (h ∘ f), Function.comp_assoc h f X,
    log_loss_entropy X f, log_loss_entropy (f ∘ X) h]
  ring

omit [DecidableEq ι] in
theorem mean_chain (J : ℝ → ℝ → ℝ) (q g : ℝ) (X : ι → α) (f : α → β) (h : β → δ) :
    meanResponse J q g X (h ∘ f ∘ X) =
      meanResponse J q g X (f ∘ X) + meanResponse J q g (f ∘ X) (h ∘ f ∘ X) := by
  rw [← Function.comp_assoc h f X, mean_response J q g X (h ∘ f), Function.comp_assoc h f X,
    mean_response J q g X f, mean_response J q g (f ∘ X) h,
    log_chain X f h, mul_add]

namespace Three

/-- Each possible merger starts with three singleton classes. -/
def alone (k i : Fin 3) : Bool := decide (i = k)

def allOne (_ : Fin 3) : Bool := true

def total (Y : Fin 3 → Bool) : ℝ :=
  ∑ i : Fin 3, log (width Y i)

def cost (p : Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → Bool) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if j ≠ i ∧ Y j = Y i then p i j else 0

theorem total_log (Y : Fin 3 → Bool) : total Y = 3 * logLoss id Y := by
  have h : ∀ i : Fin 3, width id i = 1 := by decide
  unfold logLoss total
  simp only [h, Nat.cast_one, div_one, Fintype.card_fin]
  push_cast
  ring

theorem widths : (∀ k i, width (alone k) i = if i = k then 1 else 2) ∧
    (∀ i, width allOne i = 3) := by decide

theorem two_total (k : Fin 3) : total (alone k) = 2 * log 2 := by
  unfold total
  have e : k = 0 ∨ k = 1 ∨ k = 2 := by
    revert k
    decide
  rcases e with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_succ, widths.1, show (2:Fin 3) ≠ 1 by decide, show (2:Fin 3) ≠ 0 by decide,
      show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide] <;> ring

theorem all_total : total allOne = 3 * log 3 := by
  norm_num [total, widths.2, Finset.sum_const, Finset.card_univ]

theorem cost_decomposition (p : Fin 3 → Fin 3 → ℝ) :
    cost p allOne = cost p (alone 0) + cost p (alone 1) + cost p (alone 2) := by
  norm_num [cost, Fin.sum_univ_succ, alone, allOne, show (2:Fin 3) ≠ 1 by decide, show (2:Fin 3) ≠ 0 by decide,
      show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide]
  ring

theorem strict_gap :
    total allOne < total (alone 0) + total (alone 1) + total (alone 2) := by
  rw [all_total, two_total, two_total, two_total]
  have a := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
  rw [log_pow] at a
  norm_num at a
  linarith

theorem no_fixed_weights :
    ¬ ∃ p : Fin 3 → Fin 3 → ℝ, ∀ Y : Fin 3 → Bool, cost p Y = total Y := by
  rintro ⟨p, hp⟩
  have h := cost_decomposition p
  simp only [hp] at h
  exact (ne_of_lt strict_gap) h

end Three
end R2D192
