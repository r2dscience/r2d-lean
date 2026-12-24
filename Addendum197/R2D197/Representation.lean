import R2D197.Positive

/-!
# Finite representation of stable strict comparisons

The comparison is assumed stable under all common additions on the
whole domain of bundles. The positive weights need only reproduce the
specified finite collection of strict answers.
-/

namespace R2D197

variable {ι κ : Type}

/-- Repeated strict comparisons still give a strict comparison. -/
theorem strict_bundle {R : (ι → ℕ) → (ι → ℕ) → Prop}
    (hs : StableComparison (· + ·) R) (x y : κ → ι → ℕ)
    (hr : ∀ i, R (x i) (y i)) (l : List κ) (hn : l ≠ []) :
    R (fun j => (l.map (fun i => x i j)).sum) (fun j => (l.map (fun i => y i j)).sum) := by
  induction l with
  | nil => exact (hn rfl).elim
  | cons i l ih =>
    by_cases he : l = []
    · subst l
      simpa using hr i
    · exact join_strict hs (hr i) (ih he)

/-- An order respecting common addition and coordinate dominance
has a positive numerical witness on each finite family it orders. -/
theorem finite_representation [Fintype ι] [Fintype κ]
    (labels : List ι) (nd : labels.Nodup) (cover : ∀ j, j ∈ labels)
    {R : (ι → ℕ) → (ι → ℕ) → Prop} (hs : StableComparison (· + ·) R)
    (hd : ∀ a b, (∀ j, b j ≤ a j) → ¬ R a b)
    (x y : κ → ι → ℕ) (hr : ∀ i, R (x i) (y i)) :
    ∃ w : ι → ℕ, (∀ j, 0 < w j) ∧ ∀ i, score labels w (x i) < score labels w (y i) := by
  rw [Alternative.ranking_iff labels nd cover x y]
  rintro ⟨l,hl,hbad⟩
  refine hd _ _ ?_ (strict_bundle hs x y hr l hl)
  intro j
  have e : (l.map (fun i => (y i j : ℤ) - x i j)).sum =
      ((l.map (fun i => y i j)).sum : ℤ) - ((l.map (fun i => x i j)).sum : ℤ) := by
    clear hbad hl
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]
      omega
  have h := hbad j
  rw [e] at h
  omega

end R2D197
