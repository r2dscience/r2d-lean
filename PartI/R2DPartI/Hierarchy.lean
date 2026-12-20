import R2DPartI.Background

/-!
# When one finite enclosing comparison gives terminal limits

Each level reads a distinction between enclosing witnesses. The witnesses
belong to one finite present comparison. The assumption of a common
comparison is global and can fail even if every separate level is finite.
Distinct boundary indices must differ on some pair of witnesses. No
persistence of subordinate units through different levels is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.Hierarchy
open Realization TerminalOrientation Returns

variable {I X : Type} [LinearOrder I] [Nonempty I] [Fintype X]
    (different : I → X → X → Prop)

/-- Every pair of levels can be distinguished on this comparison. -/
def Separates : Prop :=
  ∀ i j, i ≠ j → ∃ x y, ¬ (different i x y ↔ different j x y)

omit [LinearOrder I] [Nonempty I] in
theorem finite_of_separation (sep : Separates different) : Finite I := by
  let f : I → Finset (X × X) :=
    fun i => Finset.univ.filter (fun z => different i z.1 z.2)
  apply Finite.of_injective f
  intro i j h
  by_contra ne
  obtain ⟨x,y,dist⟩ := sep i j ne
  apply dist
  have eq : (x,y) ∈ f i ↔ (x,y) ∈ f j := by rw [h]
  simpa [f] using eq

/-- A finite set of witnesses gives both attained endpoints when its
readings distinguish every realized level in the linear order. -/
theorem attained (sep : Separates different) :
    ∃ lo hi : I, ∀ j, lo ≤ j ∧ j ≤ hi := by
  letI := finite_of_separation different sep
  letI := Fintype.ofFinite I
  exact ⟨Finset.univ.min' Finset.univ_nonempty, Finset.univ.max' Finset.univ_nonempty,
    fun j => ⟨Finset.min'_le _ j (Finset.mem_univ _), Finset.le_max' _ j (Finset.mem_univ _)⟩⟩

/-- A common background that reads the terminal states, with one strict
oriented loss, suffices for openness. Neither universal comparability
nor causal attribution follows from this sufficient construction. -/
theorem terminal {M : Type} (p : I → Path M)
    (sep : Separates different)
    (top : ∀ i, (∀ j, j ≤ i) →
      ∃ (b : M → ℕ) (η : Fin (p i).length → ℝ),
        (∀ m, 0 < b m) ∧ (∀ j, 0 < η j ∧ η j ≤ 1) ∧ (∃ j, η j < 1) ∧
        ∀ j, SecondLaw (Real.log ((b ((p i).state j.succ) : ℝ) /
          b ((p i).state j.castSucc))) (η j)) :
    ∃ lo hi : I, (∀ j, lo ≤ j ∧ j ≤ hi) ∧ IsOpen (p hi) := by
  obtain ⟨lo,hi,h⟩ := attained different sep
  obtain ⟨b,η,hb,hη,strict,link⟩ := top hi (fun j => (h j).2)
  exact ⟨lo,hi,h,Background.open_from_loss _ b hb η hη strict link⟩

end R2D.PartI.Hierarchy
