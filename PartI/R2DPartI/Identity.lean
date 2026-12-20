import R2DPartI.Boundary

/-!
# Relabeling and identity

A stronger check accompanying Appendix A.3, T1 and T3. The boundary
index distinguishes tagged objects by design. Here we also ask whether
classification alone singles out an untagged realization. We require such
a selection to survive every label permutation preserving that classification.
-/

set_option autoImplicit false
open scoped Classical
namespace R2D.PartI.Identity

variable {X M : Type} (B : Boundary X M)

def Fixed (μ : B.Micro) : Prop :=
  ∀ σ : Equiv.Perm B.Micro, (∀ x, B.classify (σ x) = B.classify x) → σ μ = μ

/-- Two members of a class can be exchanged without changing any class label. -/
theorem exchange {μ ν : B.Micro} (h : B.classify ν = B.classify μ) :
    ∃ σ : Equiv.Perm B.Micro, σ μ = ν ∧ ∀ x, B.classify (σ x) = B.classify x := by
  refine ⟨Equiv.swap μ ν, Equiv.swap_apply_left _ _, ?_⟩
  intro x
  by_cases hx : x = μ
  · subst x
    rw [Equiv.swap_apply_left, h]
  by_cases hy : x = ν
  · subst x
    rw [Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem fixed_iff_unique (μ : B.Micro) :
    Fixed B μ ↔ ∀ ν, B.classify ν = B.classify μ → ν = μ := by
  constructor
  · intro stable ν h
    obtain ⟨σ, hσ, same⟩ := exchange B h
    exact hσ.symm.trans (stable σ same)
  · intro only σ same
    exact only _ (same μ)

/-- A particular realization is invariant under all these relabelings
exactly in a class of multiplicity one. -/
theorem fixed_iff_one [Fintype X] (μ : B.Micro) :
    Fixed B μ ↔ B.W (B.classify μ) = 1 := by
  rw [fixed_iff_unique, Boundary.W, fiberCount, Fintype.card_eq_one_iff]
  constructor
  · intro h
    exact ⟨⟨μ, rfl⟩, fun ν => Subtype.ext (h ν.val ν.property)⟩
  · rintro ⟨x, only⟩ ν hν
    exact congrArg Subtype.val ((only ⟨ν, hν⟩).trans (only ⟨μ, rfl⟩).symm)

/-- Even a map supplied with a source state cannot choose an invariant
target in a nonsingleton fiber if the two label sets vary independently.
Additional data linking the two boundaries would change the premise. -/
theorem no_invariant_choice [Fintype X] {S : Type} (x : S) (i : M)
    (many : 1 < B.W i) :
    ¬ ∃ f : S → B.Micro, B.classify (f x) = i ∧ Fixed B (f x) := by
  rintro ⟨f, hi, hf⟩
  have h := (fixed_iff_one B (f x)).mp hf
  rw [hi] at h
  exact many.ne h.symm

end R2D.PartI.Identity
