import R2D204

/-! Check the complete import and concrete boundary cases. -/
open R2D204

example : Pairs.missing Pairs.diagonal = 2 ∧ Pairs.excess Pairs.diagonal = 2 :=
  Pairs.equal_totals_can_fail.2

example : Marks.split 2 (1 + Complex.I) = (5,1) ∧
    Marks.split 2 (-(1 + Complex.I)) = (1,5) :=
  ⟨Marks.six.2.2.1, Marks.six.2.2.2.1⟩

example : ¬ Replacement.Pass Shell.plus Shell.minus :=
  fun h => Shell.no_pure_substitute h.1

example : ∃ A B, Replacement.IsProduct Example.plus Example.minus A B :=
  (Replacement.test_iff_product Example.diagonals_zero).mp Example.diagonals_pass

example : ∀ x y : Example.G, x*y = y*x :=
  Replacement.transverse_commute Example.axes_zero Example.diagonals_zero
    Example.axes_pass Example.diagonals_pass Example.transverse

open R2D204.Contraction

example : ∃ m, m 0 = 6 ∧ ExactSteps 1 2 1 m := exact_halvings_iff.mpr (by decide)

example : ¬ ∃ m, m 0 = 6 ∧ ExactSteps 1 2 2 m := by
  rw [exact_halvings_iff]
  decide

example : ∃ m, m 0 = 27 ∧ ExactSteps 2 3 3 m :=
  (exact_steps_iff (by decide : Nat.Coprime 2 3)).mpr (by decide)

example : ¬ ∃ m, m 0 = 27 ∧ ExactSteps 2 3 4 m := by
  rw [exact_steps_iff (by decide : Nat.Coprime 2 3)]
  decide

example (z : ℂ) (hz : Complex.normSq z = 1) :
    Equator.Rotates z (Equator.south z) (Equator.north z) :=
  (Equator.unique_transition hz z).mpr rfl

-- Section 204.7. The first two reports agree and the third separates them.
example : Marks.split 2 (1 + Complex.I) = (5,1) ∧
    Marks.split 2 (1 - Complex.I) = (5,1) ∧
    Marks.split 2 (-Complex.I * (1 + Complex.I)) = (5,1) ∧
    Marks.split 2 (-Complex.I * (1 - Complex.I)) = (1,5) := by
  obtain ⟨_,_,_,a,b,c,d,_⟩ := Bridge.mirror_six
  exact ⟨a,b,c,d⟩

example : Distinction.Unresolved 1 0 Marks.total Hopf195.hopf := by
  refine Distinction.unit_unresolved _ _ ?_
  intro p hp
  obtain ⟨z,hz,eq⟩ := Hopf195.hopf_surjective hp
  exact ⟨z,hz,eq⟩

example : ¬ Distinction.Unresolved 1 0 Marks.total (Folding.fold ∘ Hopf195.hopf) :=
  Folding.both_pass_without_distinction.2.2

-- A non-right angle with sigma = 3/5 and rho = 4/5.
example : Distinction.report (3/5) (4/5) 6 (⟨4,4⟩,2) =
    Distinction.report (3/5) (4/5) 6 (⟨4,-4⟩,2) := rfl

example : Distinction.split 6 4 ≠ Distinction.split 6 (-4) := by
  norm_num [Distinction.split]
