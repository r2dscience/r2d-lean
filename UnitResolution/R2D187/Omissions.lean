import R2D187.Continuum

/-!
# Corollary 187.3 for arbitrary sets of omissions

A missing denominator-two turn leaves no choice. After discarding these
positions one obtains a finite product or a continuum according as finitely
or infinitely many choices remain. The lower bounds precede shrinking.
-/

namespace R2D187

open Cardinal

/-- Omitted positions admitting at least the two distinct signs. -/
def effectiveOmissions (q : ℕ → ℕ) (U : Set ℕ) : Set ℕ :=
  {i | i ∈ U ∧ 2 < q i}

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X) (a : Address q)

/-- Restoring all missing turns of denominator two leaves the candidate set unchanged. -/
theorem candidates_effective (hv : ∀ i, 2 ≤ q i) (U : Set ℕ) :
    Candidates N a U = Candidates N a (effectiveOmissions q U) := by
  apply Set.Subset.antisymm
  · rintro x ⟨b, hb, hx⟩
    refine ⟨b, ?_, hx⟩
    intro i hi
    by_cases h : i ∈ U
    · have hle : q i ≤ 2 := le_of_not_gt fun hgt => hi ⟨h, hgt⟩
      have hc : Fintype.card (Rotation (q i)) ≤ 1 := by
        rw [card_rotation, le_antisymm hle (hv i), Nat.totient_two]
      exact Fintype.card_le_one_iff.mp hc _ _
    · exact hb i h
  · rintro x ⟨b, hb, hx⟩
    exact ⟨b, fun i hi => hb i fun h => hi h.1, hx⟩

/-- Separation already rules out uniqueness when one omitted turn has two signs. -/
theorem unique_forces_two (hv : ∀ i, 2 ≤ q i) (U : Set ℕ)
    (hu : ∃! x, x ∈ Candidates N a U) : ∀ i ∈ U, q i = 2 := by
  intro i hi
  apply le_antisymm _ (hv i)
  by_contra! h
  let b := fun s => Function.update a i (signRotation h s)
  have mem (s : Bool) : N.point (b s) ∈ Candidates N a U := by
    refine ⟨b s, ?_, N.point_mem _⟩
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hi)) _ _
  have e := congrFun (N.point_injective (hu.unique (mem false) (mem true))) i
  simp only [b, Function.update_self] at e
  exact Bool.false_ne_true (signRotation_injective h e)

/-- Uniqueness is equivalent to omitting only turns of denominator two.
The set of omissions need not be finite. -/
theorem omissions_unique_iff (hs : N.Shrinks) (hv : ∀ i, 2 ≤ q i) (U : Set ℕ) :
    (∃! x, x ∈ Candidates N a U) ↔ ∀ i ∈ U, q i = 2 := by
  refine ⟨unique_forces_two N a hv U, ?_⟩
  intro h
  rw [candidates_effective N a hv U]
  refine ⟨N.point a, ⟨a, fun _ _ => rfl, N.point_mem _⟩, ?_⟩
  rintro x ⟨b, hb, hx⟩
  have e : b = a := by
    funext i
    exact hb i fun hi => (h i hi.1).not_gt hi.2
  exact (N.unique hs b hx).trans (congrArg N.point e)

/-- A finite product still applies to infinitely many omissions if only
finitely many of them allow more than one rotation. -/
theorem effective_omissions_count (hs : N.Shrinks) (hv : ∀ i, 2 ≤ q i) (U : Set ℕ)
    (hf : (effectiveOmissions q U).Finite) :
    Nat.card (Candidates N a U) = ∏ j ∈ hf.toFinset, Nat.totient (q j) := by
  rw [candidates_effective N a hv U]
  simpa only [hf.coe_toFinset] using finite_omissions N a hs hf.toFinset

/-- Infinitely many genuine choices give a continuum lower bound before shrinking. -/
theorem omissions_lower (U : Set ℕ) (hi : (effectiveOmissions q U).Infinite) :
    𝔠 ≤ #(Candidates N a U) :=
  (choices_lower U hi a).trans (mk_le_of_injective (witnesses N a U).injective)

/-- Once each branch gives one point, the lower bound is exact. -/
theorem omissions_continuum (hs : N.Shrinks) (U : Set ℕ)
    (hi : (effectiveOmissions q U).Infinite) : #(Candidates N a U) = #ℝ := by
  rw [mk_real]
  refine le_antisymm ?_ (omissions_lower N a U hi)
  have sub : Candidates N a U ⊆ Set.range N.point := by
    rintro x ⟨b, _, hb⟩
    exact ⟨b, (N.unique hs b hb).symm⟩
  exact (mk_le_mk_of_subset sub).trans (mk_range_le.trans (address_upper q))

/-- No intermediate countably infinite case is possible under shrinking. -/
theorem omissions_finite_iff (hs : N.Shrinks) (hv : ∀ i, 2 ≤ q i) (U : Set ℕ) :
    (Candidates N a U).Finite ↔ (effectiveOmissions q U).Finite := by
  constructor
  · intro hf
    by_contra hi
    exact (not_lt_of_ge (omissions_lower N a U hi))
      ((mk_lt_aleph0_iff.mpr hf.to_subtype).trans aleph0_lt_continuum)
  · intro hf
    rw [candidates_effective N a hv U]
    letI : Finite (effectiveOmissions q U) := hf.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_surjective _ (witnesses_onto N a hs _))

end R2D187
