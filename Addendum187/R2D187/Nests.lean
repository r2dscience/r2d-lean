import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Enclosing cells and the two directions of resolution

A branch records all the choices. At depth `n` only the first `n` choices
determine the cell. All geometric hypotheses are explicit. In particular,
nesting and separation are used before pointwise shrinking enters the proof.
-/

namespace R2D187

/-- The first `n` attachment choices agree. Positions start at zero. -/
def Agree {A : ℕ → Type} (n : ℕ) (a b : ∀ i, A i) : Prop :=
  ∀ i, i < n → a i = b i

/-- A nested family of nonempty compact cells with disjoint distinct prefixes. -/
structure Nest (A : ℕ → Type) (X : Type) [MetricSpace X] where
  cell : (∀ i, A i) → ℕ → Set X
  «prefix» : ∀ {a b n}, Agree n a b → cell a n = cell b n
  nested : ∀ a n, cell a (n+1) ⊆ cell a n
  compact : ∀ a n, IsCompact (cell a n)
  nonempty : ∀ a n, (cell a n).Nonempty
  apart : ∀ {a b n}, ¬ Agree n a b → Disjoint (cell a n) (cell b n)

namespace Nest

variable {A : ℕ → Type} {X : Type} [MetricSpace X] (N : Nest A X)

/-- Shrinking on each individual branch. The chosen depth can depend on `a`. -/
def Shrinks : Prop :=
  ∀ (a : ∀ i, A i) (ε : ℝ), 0 < ε → ∃ n : ℕ,
    ∀ x ∈ N.cell a n, ∀ y ∈ N.cell a n, dist x y < ε

/-- The compact intersection principle gives existence even without shrinking. -/
theorem exists_mem (a : ∀ i, A i) : ∃ x, ∀ n, x ∈ N.cell a n := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (N.cell a) (N.nested a) (N.nonempty a) (N.compact a 0)
    (fun n => (N.compact a n).isClosed)
  exact ⟨x, Set.mem_iInter.mp hx⟩

/-- Select one point in each intersection. Uniqueness is proved separately. -/
noncomputable def point (a : ∀ i, A i) : X := (N.exists_mem a).choose

theorem point_mem (a : ∀ i, A i) (n : ℕ) : N.point a ∈ N.cell a n :=
  (N.exists_mem a).choose_spec n

/-- A common point forces agreement of the two prefixes. -/
theorem agree_of_mem {a b : ∀ i, A i} {n : ℕ} {x : X}
    (ha : x ∈ N.cell a n) (hb : x ∈ N.cell b n) : Agree n a b := by
  by_contra h
  exact Set.disjoint_left.mp (N.apart h) ha hb

/-- Distinct complete branches have disjoint intersections. -/
theorem point_injective : Function.Injective N.point := by
  intro a b e
  funext i
  have ha := N.point_mem a (i+1)
  rw [e] at ha
  exact N.agree_of_mem ha (N.point_mem b (i+1)) i (Nat.lt_succ_self i)

/-- Shrinking identifies every point in a complete nest with its selected point. -/
theorem unique (hs : N.Shrinks) (a : ∀ i, A i) {x : X}
    (h : ∀ n, x ∈ N.cell a n) : x = N.point a := by
  by_contra hx
  obtain ⟨n, hn⟩ := hs a _ (dist_pos.mpr hx)
  exact lt_irrefl _ (hn x (h n) (N.point a) (N.point_mem a n))

/-- With branchwise shrinking, the intersection is precisely one point. -/
theorem intersection (hs : N.Shrinks) (a : ∀ i, A i) :
    (⋂ n, N.cell a n) = {N.point a} := by
  ext x
  constructor
  · exact fun hx => N.unique hs a (Set.mem_iInter.mp hx)
  · rintro (rfl : x = N.point a)
    exact Set.mem_iInter.mpr (N.point_mem a)

/-- For nested compact cells the geometric condition is also necessary.
If it failed, two points separated by at least a fixed positive tolerance
could be found together at every depth. Compactness would give such a pair
in the complete intersection. -/
theorem shrinks_iff_singleton :
    N.Shrinks ↔ ∀ a, ∃! x, ∀ n, x ∈ N.cell a n := by
  constructor
  · exact fun hs a => ⟨N.point a, N.point_mem a, fun _ h => N.unique hs a h⟩
  intro single a ε hε
  by_contra h
  push_neg at h
  let P : ℕ → Set (X × X) := fun n =>
    (N.cell a n ×ˢ N.cell a n) ∩ {p | ε ≤ dist p.1 p.2}
  have nesting (n : ℕ) : P (n+1) ⊆ P n := by
    intro z hz
    exact ⟨⟨N.nested a n hz.1.1, N.nested a n hz.1.2⟩, hz.2⟩
  have occupied (n : ℕ) : (P n).Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h n
    exact ⟨(x, y), ⟨hx, hy⟩, hxy⟩
  have compactP (n : ℕ) : IsCompact (P n) :=
    ((N.compact a n).prod (N.compact a n)).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P nesting occupied (compactP 0) (fun n => (compactP n).isClosed)
  have mem := Set.mem_iInter.mp hp
  have eq : p.1 = p.2 := (single a).unique (fun n => (mem n).1.1) (fun n => (mem n).1.2)
  have far : ε ≤ dist p.1 p.2 := (mem 0).2
  rw [eq, dist_self] at far
  exact not_le_of_gt hε far

/-- The branchwise hypothesis has exactly its usual metric formulation. -/
theorem shrinks_iff_diam_tendsto :
    N.Shrinks ↔ ∀ a, Filter.Tendsto (fun n => Metric.diam (N.cell a n)) Filter.atTop (nhds 0) := by
  constructor
  · intro hs a
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := hs a _ (half_pos hε)
    refine ⟨n, fun m hm => ?_⟩
    have sub : N.cell a m ⊆ N.cell a n := antitone_nat_of_succ_le (N.nested a) hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
    exact lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hε).le
      (fun x hx y hy => (hn x (sub hx) y (sub hy)).le)) (half_lt_self hε)
  · intro hd a ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hd a) ε hε
    have small := hn n le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg] at small
    exact ⟨n, fun _ hx _ hy =>
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem (N.compact a n).isBounded hx hy) small⟩

section BranchTopology

variable [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]

/-- A prescribed finite prefix defines a clopen neighborhood in the product topology. -/
theorem cylinder_clopen (a : ∀ i, A i) (n : ℕ) : IsClopen {b | Agree n a b} := by
  have h : {b | Agree n a b} = ⋂ i : Fin n, {b : ∀ j, A j | a i = b i} := by
    ext b
    rw [Set.mem_iInter]
    exact ⟨fun e i => e i i.isLt, fun e i hi => e ⟨i, hi⟩⟩
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {v : A i | a i = v}).preimage (continuous_apply (π := A) i)

theorem cylinder_open (a : ∀ i, A i) (n : ℕ) : IsOpen {b | Agree n a b} :=
  (cylinder_clopen a n).isOpen

/-- On a shrinking nest, the point varies continuously with the choices. -/
theorem point_continuous (hs : N.Shrinks) : Continuous N.point := by
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := hs a ε hε
  apply Filter.mem_of_superset
    ((cylinder_open a n).mem_nhds (show Agree n a a from fun _ _ => rfl))
  intro b hab
  apply hn _ _ _ (N.point_mem a n)
  rw [N.prefix hab]
  exact N.point_mem b n

/-- Compactness of the product of the finite choice sets gives continuous recovery. -/
noncomputable def homeomorph [∀ i, Finite (A i)] (hs : N.Shrinks) :
    (∀ i, A i) ≃ₜ Set.range N.point :=
  ((N.point_continuous hs).isClosedEmbedding N.point_injective).isEmbedding.toHomeomorph

theorem homeomorph_apply [∀ i, Finite (A i)] (hs : N.Shrinks) (a : ∀ i, A i) :
    (N.homeomorph hs a : X) = N.point a := rfl

end BranchTopology

variable [∀ i, Finite (A i)]

/-- Theorem 187.2, forward. At each depth, the branches with sufficiently small
cells form an open set. These increasing sets cover the compact branch space. -/
theorem uniform (hs : N.Shrinks) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ a, ∀ x ∈ N.cell a m, ∀ y ∈ N.cell a m, dist x y < ε := by
  letI : ∀ i, TopologicalSpace (A i) := fun _ => ⊥
  letI : ∀ i, DiscreteTopology (A i) := fun i => discreteTopology_bot (A i)
  let U : ℕ → Set (∀ i, A i) := fun n =>
    {a | ∀ x ∈ N.cell a n, ∀ y ∈ N.cell a n, dist x y < ε}
  have hOpen (n : ℕ) : IsOpen (U n) := by
    rw [isOpen_iff_forall_mem_open]
    intro a ha
    refine ⟨{b | Agree n a b}, ?_, cylinder_open a n, fun _ _ => rfl⟩
    intro b hab
    change ∀ x ∈ N.cell b n, ∀ y ∈ N.cell b n, dist x y < ε
    rw [← N.prefix hab]
    exact ha
  have hCover : Set.univ ⊆ ⋃ n, U n := fun a _ => Set.mem_iUnion.mpr (hs a ε hε)
  have hMono : Monotone U := by
    intro n m le a ha x hx y hy
    have sub : N.cell a m ⊆ N.cell a n := antitone_nat_of_succ_le (N.nested a) le
    exact ha x (sub hx) y (sub hy)
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover U hOpen hCover hMono.directed_le
  exact ⟨n, fun m h a => hMono h (hn (Set.mem_univ a))⟩

/-- Theorem 187.2 in terms of diameters. Halving the tolerance keeps
the bound strict even after taking a supremum over the pairwise distances. -/
theorem uniform_diam (hs : N.Shrinks) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ a, Metric.diam (N.cell a m) < ε := by
  obtain ⟨n, hn⟩ := N.uniform hs _ (half_pos hε)
  refine ⟨n, fun m hm a => ?_⟩
  exact lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le (half_pos hε).le
    (fun x hx y hy => (hn m hm a x hx y hy).le)) (half_lt_self hε)

/-- Each occupied cell at depth `n` is determined by a finite tuple of choices. -/
theorem finite_cells (n : ℕ) : (Set.range (fun a => N.cell a n)).Finite := by
  let f := fun a => N.cell a n
  let key : Set.range f → (∀ i : Fin n, A i) := fun C i => Set.rangeSplitting f C i
  have inj : Function.Injective key := by
    intro C D h
    apply Subtype.ext
    rw [← Set.apply_rangeSplitting f C, ← Set.apply_rangeSplitting f D]
    exact N.prefix fun i hi => congrFun h ⟨i, hi⟩
  exact Finite.of_injective key inj

/-- Theorem 187.2, converse. All pairs drawn from different depth-`n` cells
form a compact set disjoint from the diagonal. Its minimum distance, when
nonempty, works for all points of the cells, even before shrinking is known. -/
theorem recover (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ∀ i, A i),
    ∀ x ∈ N.cell a n, ∀ y ∈ N.cell b n, dist x y < δ → Agree n a b := by
  let C := Set.range (fun a => N.cell a n)
  letI : Finite C := (N.finite_cells n).to_subtype
  let P := {p : C × C // p.1 ≠ p.2}
  let bad := ⋃ p : P, (p.val.1.val ×ˢ p.val.2.val : Set (X × X))
  have hc (c : C) : IsCompact c.val := by
    obtain ⟨a, e⟩ := c.property
    rw [← e]
    exact N.compact a n
  have compactBad : IsCompact bad := isCompact_iUnion fun p => (hc _).prod (hc _)
  have away (z : X × X) (hz : z ∈ bad) : 0 < dist z.1 z.2 := by
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
    obtain ⟨a, ha⟩ := p.val.1.property
    obtain ⟨b, hb⟩ := p.val.2.property
    rw [← ha, ← hb] at hp
    apply dist_pos.mpr
    intro e
    apply p.property
    apply Subtype.ext
    rw [← ha, ← hb]
    exact N.prefix (N.agree_of_mem hp.1 (e.symm ▸ hp.2))
  have bound : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ bad, δ ≤ dist z.1 z.2 := by
    by_cases h : bad.Nonempty
    · obtain ⟨z, hz, hmin⟩ := compactBad.exists_isMinOn h
        (continuous_fst.dist continuous_snd).continuousOn
      exact ⟨_, away z hz, fun _ he => hmin he⟩
    · exact ⟨1, one_pos, fun z hz => (h ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ, lower⟩ := bound
  refine ⟨δ, hδ, ?_⟩
  intro a b x hx y hy hxy
  by_contra h
  let c : C := ⟨N.cell a n, a, rfl⟩
  let d : C := ⟨N.cell b n, b, rfl⟩
  have ne : c ≠ d := by
    intro eq
    have e : N.cell a n = N.cell b n := congrArg Subtype.val eq
    exact h (N.agree_of_mem hx (e ▸ hx))
  exact not_le_of_gt hxy (lower (x, y) (Set.mem_iUnion.mpr ⟨⟨(c, d), ne⟩, hx, hy⟩))

/-- A common finite depth suffices to approximate every point. -/
theorem uniform_points (hs : N.Shrinks) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (a b : ∀ i, A i), Agree n a b → dist (N.point a) (N.point b) < ε := by
  obtain ⟨n, hn⟩ := N.uniform hs ε hε
  refine ⟨n, fun a b h => hn n le_rfl a _ (N.point_mem a n) _ ?_⟩
  rw [N.prefix h]
  exact N.point_mem b n

/-- A common tolerance suffices to recover a prescribed finite prefix. -/
theorem recover_points (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : ∀ i, A i),
    dist (N.point a) (N.point b) < δ → Agree n a b := by
  obtain ⟨δ, hδ, h⟩ := N.recover n
  exact ⟨δ, hδ, fun a b => h a b _ (N.point_mem a n) _ (N.point_mem b n)⟩

end Nest
end R2D187
