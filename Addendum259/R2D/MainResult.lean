import R2D.Bridge
import R2D.Thresholds

/-! The distinction between observing an update and testing a classification. -/
namespace R2D.Addendum259.MainResult
open Reference Records Thresholds Counts

variable {F : Type} (S : Laws F) (z : ZeroCut (inducedChart S))

include z in
theorem no_reconstruction :
    ¬ ∃ inferFlag : (Nat → Bool) → F,
      ∀ q, Admissible q → inferFlag (history q A) = (inducedChart S).flag q := by
  rintro ⟨f,h⟩
  have c := h col (.inr (.inl rfl))
  rw [same_at_A,h diag (.inr (.inr rfl))] at c
  exact (third_distinct z).2 c.symm

include z in
theorem passive_and_active :
    (states.map (history col)).Perm (states.map (history diag)) ∧
    (inducedChart S).flag col ≠ (inducedChart S).flag diag ∧
    ∀ q : Reading, (fiber q false).length = 2 → ∀ x y : State,
      (q x = q y ↔ S.move (swap x y) ((inducedChart S).flag (normalized q)) =
        (inducedChart S).flag (normalized q)) :=
  ⟨law, (third_distinct z).2, balanced_recovery z⟩

end R2D.Addendum259.MainResult
