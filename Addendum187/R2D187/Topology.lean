import R2D187.Continuum
import Mathlib.Topology.Perfect
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Precision and exact identity, §§187.5–187.6

All the statements concern the subspace of realizations with one prescribed
schedule. No local connectivity hypothesis about the ambient locus is used.
-/

namespace R2D187

open Cardinal

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X)

/-- Theorem 187.2. Uniform localization and recovery for *all* points of each
finite cell. Unboundedness is only needed upstream to supply shrinking. -/
theorem theorem187_2 (hs : N.Shrinks) :
    (∀ ε : ℝ, 0 < ε → ∃ k, ∀ n ≥ k, ∀ a, Metric.diam (N.cell a n) < ε) ∧
    (∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : Address q),
      ∀ x ∈ N.cell a k, ∀ y ∈ N.cell b k, dist x y < δ → Agree k a b) :=
  ⟨N.uniform_diam hs, N.recover⟩

/-- At each sufficiently deep prefix the compatible points both have diameter
below the requested tolerance and retain the cardinality of the real line. -/
theorem precision_and_cardinality (hs : N.Shrinks) (hu : ∀ m, ∃ i, m < q i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k, ∀ n ≥ k, ∀ a : Address q, Metric.diam (AtPrefix N a n) < ε ∧
      #(AtPrefix N a n) = #ℝ := by
  obtain ⟨k, hk⟩ := N.uniform_diam hs ε hε
  refine ⟨k, fun n hn a => ⟨?_, prefix_continuum N a hs hu n⟩⟩
  have h : AtPrefix N a n ⊆ N.cell a n := by
    rintro x ⟨b, hb, hx⟩
    rw [← N.prefix hb]
    exact hx n
  exact lt_of_le_of_lt (Metric.diam_mono h (N.compact a n).isBounded) (hk n hn a)

/-- The range describes the entire fixed-schedule locus when every branch shrinks. -/
theorem full_locus (hs : N.Shrinks) (a : Address q) :
    AtPrefix N a 0 = Set.range N.point := by
  ext x
  exact ⟨fun ⟨b, _, hx⟩ => ⟨b, (N.unique hs b hx).symm⟩,
    fun ⟨b, h⟩ => ⟨b, fun _ hi => (Nat.not_lt_zero _ hi).elim, h ▸ N.point_mem b⟩⟩

/-- Changing a single choice beyond any prescribed depth is enough. -/
theorem another_address (hu : ∀ m, ∃ i, m < q i) (a : Address q) (k : ℕ) :
    ∃ b, Agree k b a ∧ b ≠ a := by
  obtain ⟨j, hj⟩ := (infinitely_many_signs hu k).nonempty
  have hjk : k ≤ j := hj.1
  by_contra! h
  have same (s : Bool) : Function.update a j (signRotation hj.2 s) = a := by
    apply h
    intro i hi
    exact Function.update_of_ne (show i ≠ j by omega) _ _
  have e := congrFun ((same true).trans (same false).symm) j
  simp only [Function.update_self] at e
  exact (by decide : true ≠ false) (signRotation_injective hj.2 e)

/-- Even the full sequence of numerical periods cannot decode the parameter.
For each fixed schedule the input to a proposed decoder is identical. -/
theorem no_period_decoder (hu : ∀ m, ∃ i, m < q i) (a : Address q) :
    ¬ ∃ decode : (ℕ → ℕ) → X, ∀ b : Address q, decode (period q) = N.point b := by
  rintro ⟨f, hf⟩
  obtain ⟨b, _, h⟩ := another_address hu a 0
  exact h (N.point_injective ((hf b).symm.trans (hf a)))

theorem locus_compact (hs : N.Shrinks) : IsCompact (Set.range N.point) :=
  isCompact_range (N.point_continuous hs)

/-- Every neighborhood in the locus contains a second point of the locus. -/
theorem locus_perfect (hs : N.Shrinks) (hu : ∀ m, ∃ i, m < q i) :
    Perfect (Set.range N.point) := by
  refine ⟨(locus_compact N hs).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := N.uniform_points hs ε hε
  obtain ⟨b, hb, hne⟩ := another_address hu a k
  exact ⟨N.point b, ⟨hsub (Metric.mem_ball.mpr (hk b a hb)), b, rfl⟩,
    fun h => hne (N.point_injective h)⟩

/-- In the subspace of points with the prescribed periods, every connected
component is a singleton. This does not assert that the point is isolated. -/
theorem component_singleton (hs : N.Shrinks) (x : Set.range N.point) :
    connectedComponent x = {x} := by
  let e := (N.homeomorph hs).symm
  apply Set.image_injective.mpr e.injective
  rw [Set.image_singleton]
  exact e.continuous.image_connectedComponent_eq_singleton x

/-- Cantor set properties in the ambient metric space. -/
theorem cantor_locus (hv : ∀ i, 2 ≤ q i) (hu : ∀ m, ∃ i, m < q i) (hs : N.Shrinks) :
    (Set.range N.point).Nonempty ∧ IsCompact (Set.range N.point) ∧
    Perfect (Set.range N.point) ∧ TotallyDisconnectedSpace (Set.range N.point) :=
  ⟨⟨_, fun i => unitRotation (hv i), rfl⟩, locus_compact N hs, locus_perfect N hs hu,
    totallyDisconnectedSpace_iff_connectedComponent_singleton.mpr (component_singleton N hs)⟩

end R2D187
