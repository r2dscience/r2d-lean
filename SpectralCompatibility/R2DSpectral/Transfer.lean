import R2DSpectral.Extrema

/-!
# Changing the comparison family

A change of field may preserve the joint spectrum without preserving
each conversion. This file transports the conclusions assuming the
joint raw images agree. It also treats extra reference labels: once
a subfamily is sharp, any larger sound family has the same endpoints.
-/

namespace R2DSpectral.Transfer
open Whole Extrema
noncomputable section
variable {ι T : Type*} [Preorder ι] [Fintype T]
    {L Ω Ω' : ι → Type*} [∀ i, Fintype (L i)]
    [∀ i, TopologicalSpace (Ω i)] [∀ i, TopologicalSpace (Ω' i)]
    {A : ∀ i, Stage T (L i) (Ω i)} {B : ∀ i, Stage T (L i) (Ω' i)}
    (D : Tower A) (E : Tower B)
    [Nonempty ι] [IsDirected ι (· ≤ ·)] [∀ i, T2Space (Ω i)]
    [∀ i, CompactSpace (Ω i)] [∀ i, T2Space (Ω' i)] [∀ i, CompactSpace (Ω' i)]

/-- Only simultaneous evaluations on the listed targets and references
are required. The two underlying arrow relations may differ. -/
theorem change_of_system
    (eq : ∀ i, Set.range (A i).point = Set.range (B i).point)
    (ec : ∀ i h, (A i).proposed h = (B i).proposed h) :
    D.system.values = E.system.values := by
  ext h
  rw [D.projection, E.projection]
  apply forall_congr'
  intro i
  rw [← (A i).local_projection, ← (B i).local_projection,
    (A i).price_iff, (B i).price_iff, ec, eq]

omit [∀ (i : ι), T2Space (Ω i)] [∀ (i : ι), CompactSpace (Ω i)] in
/-- Extracting one target from a simultaneous reading is a genuine projection.
Directedness lets the prices of other targets be read consistently as well. -/
theorem scalar_image (t : T) :
    (scalar D t).values = (fun h : T → ℝ => h t) '' D.system.values := by
  ext v
  constructor
  · rintro ⟨p, hp, hv⟩
    let i := Classical.arbitrary ι
    refine ⟨(A i).price (p i), ⟨p,hp,?_⟩, hv i⟩
    intro j
    obtain ⟨k,hj,hi⟩ := exists_ge_ge j i
    change (A j).price (p j) = (A i).price (p i)
    have h₁ : D.restrict hj (p k) = p j := hp j k hj
    have h₂ : D.restrict hi (p k) = p i := hp i k hi
    rw [← h₁, ← h₂, D.preserve, D.preserve]
  · rintro ⟨h, ⟨p,hp,hv⟩, rfl⟩
    exact ⟨p,hp,fun i => congrFun (hv i) t⟩

variable [∀ i, Nonempty (A i).fiber] [∀ i, Nonempty (L i)]

local instance compactFiber (i : ι) : CompactSpace (A i).fiber := (A i).fiber_compact

/-- Extra permitted productions using arbitrary additional shared label
sizes preserve the upper formula when every net cost is sound. -/
theorem larger_production (t : T) {costs : Set ℝ}
    (inc : production A t ⊆ costs)
    (valid : ∀ u ∈ costs, ∀ v ∈ (scalar D t).values, v ≤ u) :
    sSup (scalar D t).values = sInf costs := by
  have h := (scalar D t).sup_mem
  have hb : sSup (scalar D t).values ∈ lowerBounds costs := fun _ hu => valid _ hu _ h
  obtain ⟨u, hu, _⟩ := (above D t).mp (lt_add_one _)
  refine le_antisymm (le_csInf ⟨u, inc hu⟩ hb) ?_
  exact (csInf_le_csInf ⟨_, hb⟩ ⟨u,hu⟩ inc).trans_eq (upper_formula D t).symm

/-- The reverse direction for additional sound recovery comparisons. -/
theorem larger_recovery (t : T) {credits : Set ℝ}
    (inc : recovery A t ⊆ credits)
    (valid : ∀ u ∈ credits, ∀ v ∈ (scalar D t).values, u ≤ v) :
    sInf (scalar D t).values = sSup credits := by
  have h := (scalar D t).inf_mem
  have hb : sInf (scalar D t).values ∈ upperBounds credits := fun _ hu => valid _ hu _ h
  obtain ⟨u, hu, _⟩ := (below D t).mp (sub_one_lt _)
  refine le_antisymm ?_ (csSup_le ⟨u, inc hu⟩ hb)
  exact (lower_formula D t).trans_le (csSup_le_csSup ⟨_, hb⟩ ⟨u,hu⟩ inc)

end
end R2DSpectral.Transfer
