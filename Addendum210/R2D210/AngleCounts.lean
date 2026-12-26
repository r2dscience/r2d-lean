import R2D210.Blind
import Mathlib.Data.Fintype.Sum

/-! # Multiplicities of angular readings in a finite family

Labels are counted separately even when they carry the same parameter.
The branch sum below applies to opposite signed residuals measured from
a common origin, or after subtraction of each branch's reference angle.
-/
namespace R2D210.AngleCounts
noncomputable section
set_option autoImplicit false
open scoped Classical

variable {I : Type*} [Fintype I]

/-- Number of labels with a specified reading. -/
def count (R : I → ℝ) (y : ℝ) : ℕ := Fintype.card {i // R i = y}

theorem constant (I : Type*) [Fintype I] (b : ℝ) :
    count (fun _ : I => b) b = Fintype.card I := by
  exact Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun i => ⟨i, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem single {R : I → ℝ} (h : Function.Injective R) (i : I) :
    count R (R i) = 1 := by
  exact Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun j => Subtype.ext (h j.property)⟩

/-- A nonzero angular response preserves the exact parameter multiplicity. -/
theorem affine (p : I → ℝ) (b : ℝ) {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    count (fun i => b + p i * w) (b + y * w) = count p y := by
  unfold count
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [hw])

/-- The two summands label opposite crossings of a common radial mark. -/
def branches (p : I → ℝ) : I ⊕ I → ℝ := Sum.elim p (fun i => -p i)

/-- Erasing the direction label adds the multiplicities at opposite parameters. -/
theorem unmarked (p : I → ℝ) (b : ℝ) {w : ℝ} (hw : w ≠ 0) (y : ℝ) :
    count (fun t => b + branches p t * w) (b + y * w) = count p y + count p (-y) := by
  rw [affine (branches p) b hw]
  unfold count
  rw [← Fintype.card_sum]
  apply Fintype.card_congr
  refine Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) ?_)
  exact Equiv.subtypeEquivRight fun i => by simp [branches, neg_eq_iff_eq_neg]

end
end R2D210.AngleCounts
