import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Passing from finite enclosures to coherent global systems

A directed index can be the family of finite enclosures containing all sites of
the proposed readings. Its members need not form a sequence. At each enclosure
the compact space consists of the *joint* calibrated assignments. Restriction
preserves the readings but need not be onto.

The construction uses the compactness of a product and closed compatibility
conditions. It does not assume that the prescribed readings extend globally.
-/

namespace R2DSpectral.Extension

open Set
universe u v w

/-- The value space may be a product, so a single section must serve every
reading in the tuple. The transitions go from larger to smaller enclosures. -/
structure System {ι : Type u} [Preorder ι] (X : ι → Type v) (Y : Type w)
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] where
  restrict : ∀ {i j : ι}, i ≤ j → X j → X i
  restrict_cont : ∀ {i j : ι} (h : i ≤ j), Continuous (restrict h)
  restrict_id : ∀ {i : ι} (x : X i), restrict (le_refl i) x = x
  restrict_comp : ∀ {i j k : ι} (h : i ≤ j) (g : j ≤ k) (x : X k),
    restrict h (restrict g x) = restrict (h.trans g) x
  value : ∀ i, X i → Y
  value_cont : ∀ i, Continuous (value i)
  preserve : ∀ {i j : ι} (h : i ≤ j) (x : X j), value i (restrict h x) = value j x

namespace System

variable {ι : Type u} [Preorder ι] {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    {Y : Type w} [TopologicalSpace Y] (S : System X Y)

/-- One assignment at each enclosure, compatible under every restriction. -/
def Coherent (p : ∀ i, X i) : Prop :=
  ∀ (i j : ι) (h : i ≤ j), S.restrict h (p j) = p i

/-- Actual values on a single coherent global family. -/
def values : Set Y :=
  {y | ∃ p : ∀ i, X i, S.Coherent p ∧ ∀ i, S.value i (p i) = y}

/-- A partial specification fixes all restrictions from the enclosure i.
No constraints are imposed on the remaining coordinates. -/
private def partialSections (y : Y) (i : ι) : Set (∀ j, X j) :=
  {p | S.value i (p i) = y ∧ ∀ (j : ι) (h : j ≤ i), S.restrict h (p i) = p j}

private theorem partial_anti (y : Y) : Antitone (S.partialSections y) := by
  intro i j h p hp
  obtain ⟨hval, hres⟩ := hp
  constructor
  · rw [← hres i h, S.preserve h, hval]
  · intro l g
    rw [← hres i h, S.restrict_comp g h, hres l (g.trans h)]

private theorem partial_nonempty {y : Y} (hv : ∀ i, ∃ x, S.value i x = y)
    (i : ι) : (S.partialSections y i).Nonempty := by
  classical
  let a : ∀ j, X j := fun j => (hv j).choose
  let p : ∀ j, X j := fun j => if h : j ≤ i then S.restrict h (a i) else a j
  have hi : p i = a i := by
    dsimp [p]
    rw [dif_pos le_rfl, S.restrict_id]
  refine ⟨p, ?_, ?_⟩
  · rw [hi]
    exact (hv i).choose_spec
  · intro j h
    rw [hi]
    simp only [p, dif_pos h]

variable [∀ i, T2Space (X i)] [T2Space Y]

private theorem partial_closed (y : Y) (i : ι) :
    IsClosed (S.partialSections y i) := by
  simp only [partialSections, setOf_and, setOf_forall]
  refine IsClosed.inter (isClosed_eq ((S.value_cont i).comp (continuous_apply i))
    continuous_const) ?_
  refine isClosed_iInter (fun j => isClosed_iInter (fun h => ?_))
  exact isClosed_eq ((S.restrict_cont h).comp (continuous_apply i)) (continuous_apply j)

variable [Nonempty ι] [IsDirected ι (· ≤ ·)] [∀ i, CompactSpace (X i)]

/-- A joint value is globally possible iff it is possible at every enclosure.
The converse constructs a coherent section by compactness. -/
theorem mem_values_iff {y : Y} :
    y ∈ S.values ↔ ∀ i, ∃ x, S.value i x = y := by
  constructor
  · rintro ⟨p, _, hp⟩ i
    exact ⟨p i, hp i⟩
  · intro hv
    have hd : Directed (· ⊇ ·) (S.partialSections y) := by
      intro i j
      obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
      exact ⟨k, S.partial_anti y hi, S.partial_anti y hj⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (S.partialSections y) hd (S.partial_nonempty hv)
      (fun i => (S.partial_closed y i).isCompact) (S.partial_closed y)
    have hx := mem_iInter.mp hp
    exact ⟨p, fun i j h => (hx j).2 i h, fun i => (hx i).1⟩

/-- The projection is the intersection of the local ranges. -/
theorem values_eq_iInter : S.values = ⋂ i, range (S.value i) := by
  ext y
  rw [mem_values_iff, mem_iInter]
  rfl

/-- Joint values constitute a compact set, without any interval assumption. -/
theorem values_compact : IsCompact S.values := by
  rw [S.values_eq_iInter]
  exact (isCompact_range (S.value_cont (Classical.arbitrary ι))).of_isClosed_subset
    (isClosed_iInter fun i => (isCompact_range (S.value_cont i)).isClosed)
    (iInter_subset _ _)

/-- A closed condition on the joint reading can be imposed at all enclosures
at once as soon as it can be met in each one separately. -/
theorem closed_witness {C : Set Y} (hC : IsClosed C)
    (hv : ∀ i, ∃ x, S.value i x ∈ C) : ∃ y ∈ S.values, y ∈ C := by
  let t (i : ι) : Set Y := range (S.value i) ∩ C
  have ha : Antitone t := by
    intro i j h y hy
    obtain ⟨⟨x, rfl⟩, hc⟩ := hy
    exact ⟨⟨S.restrict h x, S.preserve h x⟩, hc⟩
  have hd : Directed (· ⊇ ·) t := by
    intro i j
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, ha hi, ha hj⟩
  have hn : ∀ i, (t i).Nonempty := by
    intro i
    obtain ⟨x, h⟩ := hv i
    exact ⟨S.value i x, ⟨x, rfl⟩, h⟩
  have hk : ∀ i, IsCompact (t i) :=
    fun i => (isCompact_range (S.value_cont i)).inter_right hC
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd hn hk (fun i => (hk i).isClosed)
  exact ⟨y, S.mem_values_iff.mpr (fun i => (mem_iInter.mp hy i).1),
    (mem_iInter.mp hy (Classical.arbitrary ι)).2⟩

variable [∀ i, Nonempty (X i)]

/-- The global family exists even when individual local points need not extend. -/
theorem values_nonempty : S.values.Nonempty := by
  obtain ⟨y, hy, _⟩ := S.closed_witness isClosed_univ
    (fun i => ⟨Classical.arbitrary (X i), mem_univ _⟩)
  exact ⟨y, hy⟩

variable (T : System X ℝ)

/-- The upper endpoint is attained by a single coherent family. -/
theorem sup_mem : sSup T.values ∈ T.values :=
  T.values_compact.sSup_mem T.values_nonempty

/-- The lower endpoint is attained by a single coherent family. -/
theorem inf_mem : sInf T.values ∈ T.values :=
  T.values_compact.sInf_mem T.values_nonempty

/-- A strict upper bound on the global maximum holds already at one enclosure. -/
theorem upper_strict {r : ℝ} :
    sSup T.values < r ↔ ∃ i, ∀ x, T.value i x < r := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨y, hy, hr⟩ := T.closed_witness (C := Ici r) isClosed_Ici hn
    exact (not_le_of_gt h) (le_trans hr (le_csSup T.values_compact.bddAbove hy))
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := T.mem_values_iff.mp T.sup_mem i
    exact hx ▸ hi x

/-- A strict lower bound on the global minimum holds already at one enclosure. -/
theorem lower_strict {r : ℝ} :
    r < sInf T.values ↔ ∃ i, ∀ x, r < T.value i x := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨y, hy, hr⟩ := T.closed_witness (C := Iic r) isClosed_Iic hn
    exact (not_le_of_gt h) (le_trans (csInf_le T.values_compact.bddBelow hy) hr)
  · rintro ⟨i, hi⟩
    obtain ⟨x, hx⟩ := T.mem_values_iff.mp T.inf_mem i
    exact hx ▸ hi x

/-- Maximum of the global values = infimum of the local maxima. -/
theorem global_sup : sSup T.values = ⨅ i, ⨆ x, T.value i x := by
  have hlocal (i : ι) : sSup T.values ≤ ⨆ x, T.value i x := by
    obtain ⟨x, hx⟩ := T.mem_values_iff.mp T.sup_mem i
    exact le_ciSup_of_le (isCompact_range (T.value_cont i)).bddAbove x hx.ge
  refine le_antisymm (le_ciInf hlocal) (le_of_forall_gt_imp_ge_of_dense ?_)
  intro r hr
  obtain ⟨i, hi⟩ := T.upper_strict.mp hr
  have hbound : BddBelow (range (fun j => ⨆ x, T.value j x)) := by
    refine ⟨sSup T.values, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hlocal j
  exact ciInf_le_of_le hbound i (ciSup_le fun x => (hi x).le)

/-- Minimum of the global values = supremum of the local minima. -/
theorem global_inf : sInf T.values = ⨆ i, ⨅ x, T.value i x := by
  have hlocal (i : ι) : (⨅ x, T.value i x) ≤ sInf T.values := by
    obtain ⟨x, hx⟩ := T.mem_values_iff.mp T.inf_mem i
    exact ciInf_le_of_le (isCompact_range (T.value_cont i)).bddBelow x hx.le
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense ?_) (ciSup_le hlocal)
  intro r hr
  obtain ⟨i, hi⟩ := T.lower_strict.mp hr
  have hbound : BddAbove (range (fun j => ⨅ x, T.value j x)) := by
    refine ⟨sInf T.values, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hlocal j
  exact le_ciSup_of_le hbound i (le_ciInf fun x => (hi x).le)

/-- The two operational endpoints coincide exactly when all feasible
readings have the same value. -/
theorem unique_iff : T.values.Subsingleton ↔ sSup T.values = sInf T.values := by
  constructor
  · intro h
    exact h T.sup_mem T.inf_mem
  · intro h x hx y hy
    have hu (a : ℝ) (ha : a ∈ T.values) : a = sSup T.values := by
      refine le_antisymm (le_csSup T.values_compact.bddAbove ha) ?_
      rw [h]
      exact csInf_le T.values_compact.bddBelow ha
    exact (hu x hx).trans (hu y hy).symm

end System
end R2DSpectral.Extension
