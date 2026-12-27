/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 217. The two observers, and the pressure-volume example.
-/
import R2D.Readings217
import R2D.Table217

namespace R2D.Addendum217.Examples

private def sameBeat : List Sites := [(false,false),(true,true)]
private def opposite : List Sites := [(false,true),(true,false)]
private def marks (p : Sites → Bool) (xs : List Sites) :=
  ((xs.map p).count false,(xs.map p).count true)

/-- A loss of correspondence can change the answer despite identical
counts of each mark on each sheet. -/
theorem lost_pairing :
    marks Prod.fst sameBeat = marks Prod.fst opposite ∧
    marks Prod.snd sameBeat = marks Prod.snd opposite ∧
    sameBeat.any together = true ∧ opposite.any together = false := by decide

private def three : List Pair217 := [(0,0),(0,1),(1,0)]
private def four : List Pair217 := three ++ [(1,1)]

private theorem common_one (E : List Pair217) (hne : E ≠ []) (hc : Connected217 E) :
    (labels217 (tag217 E) E).length = 1 := by
  obtain ⟨x,hx⟩ : ∃ x, x ∈ E := by cases E with
    | nil => contradiction
    | cons x xs => exact ⟨x,by simp⟩
  have sub : labels217 (tag217 E) E ⊆ [tag217 E x] := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_labels217.mp hz
    exact List.mem_singleton.mpr ((tag_correct217 E y hy x hx).mpr (hc y hy x hx))
  have low := List.length_pos_of_mem
    ((mem_labels217 (f := tag217 E) (z := tag217 E x)).mpr ⟨x,hx,rfl⟩)
  have hi := count_subset217 (nodup_labels217 _ _) sub
  rw [List.length_singleton] at hi
  omega

private theorem can_reach (E : List Pair217)
    (row : ∀ x ∈ E, (x.1,0) ∈ E) : Connected217 E := by
  intro x hx y hy
  have p : Link217 E x (x.1,0) := .step .refl (row x hx) (.inl rfl)
  have q : Link217 E x (y.1,0) := .step p (row y hy) (.inr rfl)
  exact .step q hy (.inl rfl)

theorem add_fourth_square :
    (left217 three).length = 2 ∧ (right217 three).length = 2 ∧
    (left217 four).length = 2 ∧ (right217 four).length = 2 ∧
    (labels217 (tag217 three) three).length = 1 ∧
    (labels217 (tag217 four) four).length = 1 ∧
    three.length = 3 ∧ four.length = 4 ∧
    (1,1) ∉ three ∧ (1,1) ∈ four := by
  refine ⟨by decide,by decide,by decide,by decide,
    common_one three (by decide) (can_reach _ ?_),
    common_one four (by decide) (can_reach _ ?_),by decide⟩
  · simp [three]
  · simp [three,four]

/-- For positive ejected volume d the signed changes are -d during
ejection and d on return. This finite sum models the rectangular loop.
The proof is algebraic, without a physiological premise. -/
def workOut (eject fill d : Int) := -(eject * (-d) + fill * d)

theorem rectangle_work (high low d : Int) :
    workOut high low d = (high - low) * d ∧
    workOut low high d = -workOut high low d := by
  simp only [workOut,Int.mul_neg,Int.sub_mul]
  omega

end R2D.Addendum217.Examples
