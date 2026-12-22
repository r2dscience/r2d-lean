import R2DProofs

/-! Independent checks for Addendum 185. -/
set_option autoImplicit false
noncomputable section
open R2D.Proofs MetricRead Addendum185

example : Receiver.Fits (BoundaryFamily.paired 13) 12 ∧
    ¬ Receiver.Fits (BoundaryFamily.paired 12) 12 := by
  rw [Receiver.fits_iff,Receiver.fits_iff,BoundaryFamily.paired_capacity,
    BoundaryFamily.paired_capacity]
  decide

example : (CycleCuts.readings 0).length = 15 ∧ (CycleCuts.readings 1).length = 19 ∧
    (CycleCuts.readings 2).length = 20 := CycleCuts.distinct_counts

example : ¬ ConservedSplits.Conserved ConservedSplits.drop := ConservedSplits.no_conserved

example : CompatibleLimits.Individual FiniteCycles.read FiniteCycles.E ∧
    ¬ CompatibleLimits.Realizes FiniteCycles.read FiniteCycles.E :=
  ⟨IndividualCycles.individually,IndividualCycles.fails⟩

example : Span.CanCompare 3 5 2 ∧ ¬ Span.CanCompare 2 5 2 := by
  rw [Span.compare_iff _ _ (by decide),Span.compare_iff _ _ (by decide)]
  decide

example : Both 2 2 1 ∧ Both 2 1 2 := by
  rw [both_iff (by decide) (by decide) (by decide),
    both_iff (by decide) (by decide) (by decide)]
  decide

example : OnlyFirst 2 3 1 := (first_iff (by decide) (by decide) (by decide)).mpr (by decide)

example : needed 5 2 = 4 := by
  have a (k : ℕ) (h : 2 ≤ k) : needed 5 2 ≤ k ↔ 2 ≤ (k-1)*5 ∧ 5 ≤ (k-1)*2 :=
    (minimum (by decide) (by decide) h).symm.trans (both_iff (by decide) (by decide) (by omega))
  have lo : ¬ needed 5 2 ≤ 3 := by rw [a 3 (by decide)]; decide
  have hi : needed 5 2 ≤ 4 := by rw [a 4 (by decide)]; decide
  omega

example : needed 3 1 = 4 ∧ needed 1 3 = 4 := by
  have f : 2 ≤ needed 3 1 := (achieves (by decide) (by decide)).1
  have a := (achieves (d := 3) (r := 1) (by decide) (by decide)).2
  rw [both_iff (by decide) (by decide) (by omega)] at a
  have k : needed 3 1 ≤ 4 :=
    (minimum (by decide) (by decide) (by decide)).mp
      ((both_iff (by decide) (by decide) (by decide)).mpr (by decide))
  have e : needed 1 3 = needed 3 1 := by unfold needed; rw [reverse 3 1,abs_neg]
  omega

example (n : ℕ) : Both (n+1) (n+1) 1 :=
  (both_iff (by omega) (by omega) (by omega)).mpr
    ⟨Nat.mul_pos (by omega) (by omega),by simp⟩

example : R2D.PartI.Carry.Determines
    (Recovery185.observed (fun x : Horizons.Record => x.1 == x.2) id 2 3 1) id :=
  Recovery185.agreement (Or.inl ((first_iff (by decide) (by decide) (by decide)).mpr (by decide)))

example : ¬ R2D.PartI.Carry.Determines
    (Recovery185.observed (fun _ : Horizons.Record => ()) id 2 3 1) Prod.snd :=
  (Recovery185.square_d ((first_iff (by decide) (by decide) (by decide)).mpr (by decide))).2
