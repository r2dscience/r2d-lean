import R2DPartI.StableReading
import R2DPartI.TerminalOrientation

/-!
# The effect of further replacement on an orientation symmetry

Orientation need not be invisible to the enclosing comparison. If both
orders remain admissible and reversing is a symmetry of the specified
current labels and the entire continuation table, though, the ambiguity
persists at every depth. The statement makes no assumption of microscopic
reversibility or of invariance of a directed physical comparison.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.PartI.OrientationTest
open StableReading TerminalOrientation Returns

variable {X A M N : Type} [Fintype X]
    (read : X → M) (ways : A → X → X → ℕ) (σ : Equiv.Perm X)
    (neutral : ∀ x, read (σ x) = read x)
    (equivariant : ∀ a x y, ways a (σ x) (σ y) = ways a x y)

include neutral equivariant in
theorem every_stage (n : ℕ) (x : X) : same read ways n (σ x) x := by
  induction n generalizing x with
  | zero => exact neutral x
  | succ n ih =>
    refine ⟨ih x, ?_⟩
    intro a f hf
    unfold extend
    rw [← Equiv.sum_comp σ (fun y => ways a (σ x) y * f y)]
    exact Finset.sum_congr rfl fun y _ => by rw [equivariant, hf _ _ (ih y)]

include neutral equivariant in
theorem unchanged (x : X) : label read ways (σ x) = label read ways x :=
  (label_iff read ways _ _).mpr (every_stage read ways σ neutral equivariant _ x)

include neutral equivariant in
theorem no_orientation (paths : X → Path N) (x : X)
    (h : IsOpen (paths x)) (rev : paths (σ x) = backwards (paths x)) :
    ¬ Carry.Determines (label read ways) (fun t => imbalance (paths t)) :=
  neutral_insufficient paths _ x (σ x) h rev (unchanged read ways σ neutral equivariant x).symm

/-- Two cuts differing in the total for one extension test will
already be separated after one refinement, even from identical labels. -/
theorem visible {x y : X} (a : A)
    (diff : (∑ z, ways a x z) ≠ ∑ z, ways a y z) :
    label read ways x ≠ label read ways y := by
  intro h
  have r := (label_iff read ways x y).mp h
  have e := (stable_final read ways).2.2 a (fun _ => 1) (fun _ _ _ => rfl) x y r
  exact diff (by simpa [extend] using e)

end R2D.PartI.OrientationTest
