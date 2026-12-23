import R2D187.Nests
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.Real.Cardinality

/-!
# The space of all realizations before shrinking

For connected compact cells a complete address identifies a connected component.
Distinct components can be separated by the finite record even when that record
fails to distinguish the points within a component. A branch with even two
different points contains at least a continuum of points.
-/

namespace Resolution

open Set Cardinal R2D187

variable {A : ℕ → Type} {X : Type} [MetricSpace X] (N : Nest A X)

/-- Every realization of one complete address. -/
def fiber (a : ∀ i, A i) : Set X := ⋂ n, N.cell a n

/-- All realizations of all infinite addresses, including all points of a fiber. -/
def limitLocus : Set X := {x | ∃ a, x ∈ fiber N a}

theorem fiber_nonempty (a : ∀ i, A i) : (fiber N a).Nonempty :=
  ⟨N.point a, mem_iInter.mpr (N.point_mem a)⟩

theorem fiber_compact (a : ∀ i, A i) : IsCompact (fiber N a) :=
  (N.compact a 0).of_isClosed_subset
    (isClosed_iInter fun n => (N.compact a n).isClosed) (iInter_subset _ 0)

/-- Every open neighborhood of the full fiber already contains a finite cell.
This is a consequence of compact nesting alone. -/
theorem finite_cell_in_open (a : ∀ i, A i) {U : Set X} (ho : IsOpen U)
    (h : fiber N a ⊆ U) : ∃ n, N.cell a n ⊆ U := by
  by_contra! hn
  let B := fun n => N.cell a n ∩ Uᶜ
  have ne (n) : (B n).Nonempty := not_subset.mp (hn n)
  have hB (n) : IsCompact (B n) := (N.compact a n).inter_right ho.isClosed_compl
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B (fun n _ hz => ⟨N.nested a n hz.1, hz.2⟩) ne (hB 0)
    (fun n => (hB n).isClosed)
  have mem := mem_iInter.mp hx
  exact (mem 0).2 (h (mem_iInter.mpr fun n => (mem n).1))

/-- The nested intersection remains connected, including the nonshrinking case. -/
theorem fiber_connected (hc : ∀ a n, IsConnected (N.cell a n)) (a : ∀ i, A i) :
    IsConnected (fiber N a) := by
  refine ⟨fiber_nonempty N a, isPreconnected_closed_iff.mpr ?_⟩
  intro F G hF hG cover u v
  by_contra none
  have compact := fiber_compact N a
  have sep : Disjoint (fiber N a ∩ F) (fiber N a ∩ G) :=
    disjoint_left.mpr fun x hx hy => none ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U,V,hU,hV,hFU,hGV,hsep⟩ :=
    SeparatedNhds.of_isCompact_isCompact (compact.inter_right hF) (compact.inter_right hG) sep
  have cov : fiber N a ⊆ U ∪ V := by
    intro x hx
    rcases cover hx with h | h
    · exact Or.inl (hFU ⟨hx,h⟩)
    · exact Or.inr (hGV ⟨hx,h⟩)
  obtain ⟨n, hn⟩ := finite_cell_in_open N a (hU.union hV) cov
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  obtain ⟨z,_,hz,hz'⟩ := (hc a n).isPreconnected U V hU hV hn
    ⟨x, mem_iInter.mp hx.1 n, hFU hx⟩ ⟨y, mem_iInter.mp hy.1 n, hGV hy⟩
  exact disjoint_left.mp hsep hz hz'

/-- Distance from one realization takes every value up to the distance to
any other. Even one unresolved pair entails at least continuum ambiguity. -/
theorem fiber_continuum_lower (hc : ∀ a n, IsConnected (N.cell a n))
    {a : ∀ i, A i} {x y : X} (hx : x ∈ fiber N a) (hy : y ∈ fiber N a) (ne : x ≠ y) :
    #ℝ ≤ #(fiber N a) := by
  let f := fun z => dist x z
  have image : Icc (f x) (f y) ⊆ f '' fiber N a :=
    (fiber_connected N hc a).isPreconnected.intermediate_value hx hy
      (continuous_const.dist continuous_id).continuousOn
  have hlt : f x < f y := by
    simp only [f, dist_self]
    exact dist_pos.mpr ne
  rw [mk_real, ← mk_Icc_real hlt]
  exact (mk_le_mk_of_subset image).trans mk_image_le

/-- With connected cells, a countable upper bound per complete address suffices.
This implication requires no bound on the number of branches. -/
theorem shrinks_iff_countable_fibers (hc : ∀ a n, IsConnected (N.cell a n)) :
    N.Shrinks ↔ ∀ a, (fiber N a).Countable := by
  constructor
  · intro hs a
    rw [fiber, N.intersection hs a]
    exact countable_singleton _
  intro h
  apply N.shrinks_iff_singleton.mpr
  intro a
  refine ⟨N.point a, N.point_mem a, fun x hx => ?_⟩
  by_contra ne
  have big := fiber_continuum_lower N hc (a := a) (mem_iInter.mpr hx)
    (mem_iInter.mpr (N.point_mem a)) ne
  rw [mk_real] at big
  exact not_le_of_gt aleph0_lt_continuum (big.trans (mk_le_aleph0_iff.mpr (h a).to_subtype))

variable [∀ i, Finite (A i)]

/-- Every connected subset of the limiting locus stays in one address.
At depth n all other cells together form a closed set disjoint from this cell. -/
theorem preconnected_subset_fiber {a : ∀ i, A i} {x : X} (hx : x ∈ fiber N a)
    {S : Set X} (hs : S ⊆ limitLocus N) (conn : IsPreconnected S) (mem : x ∈ S) :
    S ⊆ fiber N a := by
  apply subset_iInter
  intro n
  let D := Set.range (fun b => N.cell b n) \ {N.cell a n}
  let B := ⋃ c ∈ D, c
  have hD : D.Finite := (N.finite_cells n).diff
  have closed : IsClosed B := by
    apply hD.isClosed_biUnion
    intro c hl
    obtain ⟨b,rfl⟩ := hl.1
    exact (N.compact b n).isClosed
  have sep : Disjoint (N.cell a n) B := by
    apply disjoint_left.mpr
    intro z hz hy
    obtain ⟨c, h, hc⟩ := mem_iUnion₂.mp hy
    obtain ⟨b,rfl⟩ := h.1
    exact h.2 (N.prefix (N.agree_of_mem hc hz))
  have cover : S ⊆ N.cell a n ∪ B := by
    intro y hy
    obtain ⟨b,hb⟩ := hs hy
    have hc := mem_iInter.mp hb n
    by_cases he : N.cell b n = N.cell a n
    · exact Or.inl (he ▸ hc)
    · exact Or.inr (mem_iUnion₂.mpr ⟨N.cell b n, ⟨⟨b,rfl⟩,he⟩, hc⟩)
  intro y hy
  rcases cover hy with h | h
  · exact h
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp conn _ _
    (N.compact a n).isClosed closed cover ⟨x, mem, mem_iInter.mp hx n⟩ ⟨y,hy,h⟩
  exact (disjoint_left.mp sep hz hz').elim

/-- The enclosing address recovers exactly the connected component, whether
that component contains one point or a continuum of them. -/
theorem component_eq_fiber (hc : ∀ a n, IsConnected (N.cell a n))
    {a : ∀ i, A i} {x : X} (hx : x ∈ fiber N a) :
    connectedComponentIn (limitLocus N) x = fiber N a := by
  have sub : fiber N a ⊆ limitLocus N := fun _ h => ⟨a,h⟩
  exact Subset.antisymm
    (preconnected_subset_fiber N hx (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (sub hx)))
    ((fiber_connected N hc a).isPreconnected.subset_connectedComponentIn hx sub)

/-- In this setting shrinking is equivalent to total disconnectedness of
the actual limiting locus. Total disconnectedness of the address space alone
does not supply the condition. -/
theorem shrinks_iff_totallyDisconnected (hc : ∀ a n, IsConnected (N.cell a n)) :
    N.Shrinks ↔ IsTotallyDisconnected (limitLocus N) := by
  constructor
  · intro hs S hS conn x hx y hy
    obtain ⟨a,ha⟩ := hS hx
    have hb := preconnected_subset_fiber N ha hS conn hx hy
    exact (N.unique hs a (mem_iInter.mp ha)).trans (N.unique hs a (mem_iInter.mp hb)).symm
  intro ht
  apply (shrinks_iff_countable_fibers N hc).mpr
  intro a
  exact (ht (fiber N a) (fun _ h => ⟨a,h⟩) (fiber_connected N hc a).isPreconnected).countable

end Resolution
