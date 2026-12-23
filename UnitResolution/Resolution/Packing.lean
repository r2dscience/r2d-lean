import R2D187.Continuum

/-!
# A finite packing bound for repeated restrictions

Follow a single branch. If the chosen child leaves some point of its
parent at least δ away, that point is at least δ from all later cells.
A cover of the root by K open balls of radius δ/2 therefore pays for
at most K such steps. This argument uses no rates for the diameters.

The converse below uses finite branching. Once all sufficiently deep
cells are small, a positive separation distance at each of finitely
many early depths supplies the required common bound.
-/

namespace Resolution

open R2D187 Metric

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X)

/-- A finite cover bounds how often a positive amount of the parent
can be lost, even if these depths are sparse or irregular. -/
theorem loss_budget (a : Address q) (δ : ℝ)
    (t : Finset X) (cover : ∀ x ∈ N.cell a 0, ∃ c ∈ t, dist x c < δ / 2)
    (s : Finset ℕ) (step : ∀ j ∈ s, ∃ x ∈ N.cell a j,
      ∀ y ∈ N.cell a (j+1), δ ≤ dist x y) :
    s.card ≤ t.card := by
  classical
  have select (j : s) : ∃ x ∈ N.cell a j.val,
      ∀ y ∈ N.cell a (j.val+1), δ ≤ dist x y := step j.val j.property
  choose x mem far using select
  have nest : Antitone (N.cell a) := antitone_nat_of_succ_le (N.nested a)
  have near (j : s) : ∃ c : t, dist (x j) c.val < δ / 2 := by
    obtain ⟨c, hc, h⟩ := cover _ (nest (Nat.zero_le j.val) (mem j))
    exact ⟨⟨c,hc⟩, h⟩
  choose f hf using near
  have diff (i j : s) (h : i.val < j.val) : f i ≠ f j := by
    intro eq
    have wide := far i (x j) (nest (Nat.succ_le_iff.mpr h) (mem j))
    have close := hf i
    rw [eq] at close
    have narrow := lt_of_le_of_lt (dist_triangle_right (x i) (x j) (f j).val)
      (add_lt_add close (hf j))
    rw [add_halves] at narrow
    exact (not_le_of_gt narrow) wide
  refine Finset.card_le_card_of_injective (f := f) ?_
  intro i j h
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact (diff i j hlt h).elim
  · exact Subtype.ext he
  · exact (diff j i hgt h.symm).elim

/-- At a genuine split, if a child remains at least ε across, some point
of its parent stays a common positive distance δ from the entire child.
The same δ works across all branches and all depths for this ε. -/
def SplitLoss : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : Address q) (j : ℕ), 2 < q j → ε ≤ diam (N.cell a (j+1)) →
      ∃ x ∈ N.cell a j, ∀ y ∈ N.cell a (j+1), δ ≤ dist x y

/-- Only infinitely many genuine splits are needed, even for bounded schedules. -/
theorem shrinks_of_splitLoss (hi : {j | 2 < q j}.Infinite)
    (h : SplitLoss N) : N.Shrinks := by
  intro a ε hε
  obtain ⟨δ, hδ, gap⟩ := h ε hε
  obtain ⟨T, hT, cov⟩ := Metric.totallyBounded_iff.mp (N.compact a 0).totallyBounded
    (δ/2) (half_pos hδ)
  have cover : ∀ x ∈ N.cell a 0, ∃ c ∈ hT.toFinset, dist x c < δ / 2 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cov hx)
    exact ⟨y, hT.mem_toFinset.mpr hy, mem_ball.mp hxy⟩
  obtain ⟨s, sub, count⟩ := hi.exists_subset_card_eq (hT.toFinset.card + 1)
  by_contra! big
  have steps : ∀ j ∈ s, ∃ x ∈ N.cell a j, ∀ y ∈ N.cell a (j+1), δ ≤ dist x y := by
    intro j hj
    obtain ⟨x, hx, y, hy, d⟩ := big (j+1)
    exact gap a j (sub hj) (d.trans (dist_le_diam_of_mem (N.compact a (j+1)).isBounded hx hy))
  have lim := loss_budget N a δ _ cover s steps
  omega

/-- A different admissible continuation exists exactly where we need one. -/
theorem sibling_at (a : Address q) (j : ℕ) (h : 2 < q j) :
    ∃ b : Address q, Agree j a b ∧ a j ≠ b j := by
  have other : ∃ r : Rotation (q j), a j ≠ r := by
    by_contra! eq
    exact Bool.false_ne_true (signRotation_injective h
      ((eq (signRotation h false)).symm.trans (eq (signRotation h true))))
  obtain ⟨r, hr⟩ := other
  refine ⟨Function.update a j r, ?_, ?_⟩
  · intro i hi
    exact (Function.update_of_ne hi.ne _ _).symm
  · rwa [Function.update_self]

/-- Shrinking forces the bound. Only finitely many early levels can have
a child above the threshold and each such level has a positive gap. -/
theorem splitLoss_of_shrinks (hs : N.Shrinks) : SplitLoss N := by
  intro ε hε
  obtain ⟨k, small⟩ := N.uniform_diam hs ε hε
  choose d pos recover using N.recover
  have ne : (Finset.range (k+1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  obtain ⟨i, _, minimal⟩ := Finset.exists_min_image _ d ne
  refine ⟨d i, pos i, ?_⟩
  intro a j hj wide
  have early : j+1 < k := lt_of_not_ge fun late => (not_le_of_gt (small _ late a)) wide
  have low := minimal (j+1) (Finset.mem_range.mpr (Nat.lt_succ_of_lt early))
  obtain ⟨b, same, diff⟩ := sibling_at a j hj
  obtain ⟨x, hx⟩ := N.nonempty b (j+1)
  refine ⟨x, ?_, ?_⟩
  · rw [N.prefix same]
    exact N.nested b j hx
  · intro y hy
    refine low.trans (le_of_not_gt ?_)
    intro hxy
    exact diff (recover (j+1) b a x hx y hy hxy j (Nat.lt_succ_self j)).symm

/-- A criterion in terms of individual parent-child comparisons. -/
theorem shrinks_iff_splitLoss (hi : {j | 2 < q j}.Infinite) :
    N.Shrinks ↔ SplitLoss N :=
  ⟨splitLoss_of_shrinks N, shrinks_of_splitLoss N hi⟩

/-- One sufficient source of the gap. A visibly large child has a sibling
of appreciable diameter, and each such sibling contains a ball relative to
its parent at a scale controlled by that diameter threshold. -/
def ComparableSiblings : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (a : Address q) (j : ℕ), 2 < q j → ε ≤ diam (N.cell a (j+1)) →
      ∃ b : Address q, Agree j a b ∧ a j ≠ b j ∧ η ≤ diam (N.cell b (j+1))

def ThickChildren : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (b : Address q) (j : ℕ), η ≤ diam (N.cell b (j+1)) →
      ∃ x ∈ N.cell b (j+1), ball x δ ∩ N.cell b j ⊆ N.cell b (j+1)

theorem splitLoss_of_sibling_geometry (hc : ComparableSiblings N)
    (ht : ThickChildren N) : SplitLoss N := by
  intro ε hε
  obtain ⟨η, hη, other⟩ := hc ε hε
  obtain ⟨δ, hδ, thick⟩ := ht η hη
  refine ⟨δ, hδ, ?_⟩
  intro a j hj wide
  obtain ⟨b, same, diff, large⟩ := other a j hj wide
  obtain ⟨x, hx, inside⟩ := thick b j large
  refine ⟨x, ?_, ?_⟩
  · rw [N.prefix same]
    exact N.nested b j hx
  · intro y hy
    apply le_of_not_gt
    intro close
    have inParent := N.nested a j hy
    rw [N.prefix same] at inParent
    have inSibling := inside ⟨mem_ball.mpr (by rwa [dist_comm]), inParent⟩
    exact diff (N.agree_of_mem hy inSibling j (Nat.lt_succ_self j))

/-- Apply the criterion to the unbounded denominator hypothesis of Addendum 187.
This is conditional on the two stated geometric hypotheses. -/
theorem shrinks_of_sibling_geometry (hu : ∀ m, ∃ i, m < q i)
    (hc : ComparableSiblings N) (ht : ThickChildren N) : N.Shrinks :=
  shrinks_of_splitLoss N ((infinitely_many_signs hu 0).mono (fun _ hj => hj.2))
    (splitLoss_of_sibling_geometry N hc ht)


/-- Every compact nest eventually changes by less than the chosen tolerance
at each individual step, even when it retains an extended intersection. -/
theorem eventually_close_steps (a : Address q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k, ∀ j ≥ k, ∀ x ∈ N.cell a j, ∃ y ∈ N.cell a (j+1), dist x y < δ := by
  let bad := {j : ℕ | ∃ x ∈ N.cell a j, ∀ y ∈ N.cell a (j+1), δ ≤ dist x y}
  have fin : bad.Finite := by
    apply Set.not_infinite.mp
    intro hi
    obtain ⟨T, hT, cov⟩ := Metric.totallyBounded_iff.mp (N.compact a 0).totallyBounded
      (δ/2) (half_pos hδ)
    have cover : ∀ x ∈ N.cell a 0, ∃ c ∈ hT.toFinset, dist x c < δ / 2 := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cov hx)
      exact ⟨y, hT.mem_toFinset.mpr hy, mem_ball.mp hxy⟩
    obtain ⟨s, sub, count⟩ := hi.exists_subset_card_eq (hT.toFinset.card + 1)
    have lim := loss_budget N a δ _ cover s (fun _ hj => sub hj)
    omega
  obtain ⟨k, bound⟩ := fin.bddAbove
  refine ⟨k+1, ?_⟩
  intro j hj x hx
  by_contra! far
  exact (not_le_of_gt hj) (bound (show j ∈ bad from ⟨x, hx, far⟩))

/-- If shrinking fails, the same branch retains a fixed positive extent
at all depths while its successive cells eventually differ as little as
desired. The diameter and the loss at a single step are distinct readings. -/
theorem persistent_extent (h : ¬ N.Shrinks) :
    ∃ (a : Address q) (ε : ℝ), 0 < ε ∧ (∀ j, ε ≤ diam (N.cell a j)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ k, ∀ j ≥ k,
        ∀ x ∈ N.cell a j, ∃ y ∈ N.cell a (j+1), dist x y < δ := by
  unfold Nest.Shrinks at h
  push_neg at h
  obtain ⟨a, ε, hε, far⟩ := h
  refine ⟨a, ε, hε, ?_, eventually_close_steps N a⟩
  intro j
  obtain ⟨x, hx, y, hy, d⟩ := far j
  exact d.trans (dist_le_diam_of_mem (N.compact a j).isBounded hx hy)

end Resolution
