import R2D187.Nests
import R2D187.Rotations
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Two symbolic models of resolution

A point in this example is its complete sequence of relative rotations.
A cell records an initial sequence. Two different points have distance
2⁻ᵏ when their first difference is at index k, starting from zero.

This construction supplies an example of compact, separated, shrinking
cells. Its metric is chosen here. No claim about the rate of shrinking
in the complex parameter plane follows from this example.

The second model preserves the same addresses and adds a tag that no
prefix resolves. Each complete intersection then has exactly two points.
-/

namespace R2D187.Model

attribute [local instance] PiNat.metricSpace

/-- The cells consist of all sequences that agree with the given initial choices. -/
noncomputable def cylinders (q : ℕ → ℕ) :
    Nest (fun i => Rotation (q i)) (∀ i, Rotation (q i)) where
  cell := PiNat.cylinder
  «prefix» := fun h => PiNat.mem_cylinder_iff_eq.mp h
  nested := fun a n => PiNat.cylinder_anti a (Nat.le_succ n)
  compact := by
    intro a n
    rw [PiNat.cylinder_eq_pi]
    exact (isClosed_set_pi fun _ _ => isClosed_singleton).isCompact
  nonempty := fun a n => ⟨a, PiNat.self_mem_cylinder a n⟩
  apart := by
    intro a b n h
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact h fun i hi => (hx i hi).symm.trans (hy i hi)

/-- All points within one cell of depth n are at most 2⁻ⁿ apart. -/
theorem cylinders_bound (q : ℕ → ℕ) (a : ∀ i, Rotation (q i)) (n : ℕ)
    {x y : ∀ i, Rotation (q i)} (hx : x ∈ (cylinders q).cell a n)
    (hy : y ∈ (cylinders q).cell a n) : dist x y ≤ (1 / 2 : ℝ) ^ n := by
  apply PiNat.mem_cylinder_iff_dist_le.mp
  exact fun i hi => (hx i hi).trans (hy i hi).symm

/-- Branchwise shrinking follows directly from the chosen product metric. -/
theorem cylinders_shrink (q : ℕ → ℕ) : (cylinders q).Shrinks := by
  intro a ε hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  exact ⟨n, fun _ hx _ hy => (cylinders_bound q a n hx hy).trans_lt hn⟩

/-- Intersecting the nested cells recovers the original sequence. -/
theorem cylinders_point (q : ℕ → ℕ) (a : ∀ i, Rotation (q i)) :
    (cylinders q).point a = a :=
  ((cylinders q).unique (cylinders_shrink q) a (fun n => PiNat.self_mem_cylinder a n)).symm

/-- The two copies of each address carry tags 0 and 1. Every cell retains both. -/
noncomputable def doubled (q : ℕ → ℕ) :
    Nest (fun i => Rotation (q i)) ((∀ i, Rotation (q i)) × ℝ) where
  cell := fun a n => (cylinders q).cell a n ×ˢ {0, 1}
  «prefix» := by
    intro a b n h
    rw [(cylinders q).prefix h]
  nested := fun a n _ hx => ⟨(cylinders q).nested a n hx.1, hx.2⟩
  compact := fun a n => ((cylinders q).compact a n).prod (Set.toFinite _).isCompact
  nonempty := fun a n => ⟨(a, 0), PiNat.self_mem_cylinder a n, Set.mem_insert _ _⟩
  apart := by
    intro a b n h
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp ((cylinders q).apart h) hx.1 hy.1

/-- Even after every rotation has been specified, both tags survive. -/
theorem doubled_intersection (q : ℕ → ℕ) (a : ∀ i, Rotation (q i)) :
    (⋂ n, (doubled q).cell a n) = {(a, 0), (a, 1)} := by
  ext ⟨x, t⟩
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hx : x = a :=
      ((cylinders q).unique (cylinders_shrink q) a (fun n => (h n).1)).trans (cylinders_point q a)
    have ht : t = 0 ∨ t = 1 := (h 0).2
    subst x
    rcases ht with rfl | rfl <;> simp
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun n => ⟨PiNat.self_mem_cylinder _ n, Or.inl rfl⟩
    · exact fun n => ⟨PiNat.self_mem_cylinder _ n, Or.inr rfl⟩

/-- Each complete fiber has exactly two elements. -/
theorem doubled_count (q : ℕ → ℕ) (a : ∀ i, Rotation (q i)) :
    (⋂ n, (doubled q).cell a n).ncard = 2 := by
  rw [doubled_intersection]
  exact Set.ncard_pair (by simp)

/-- On a nonempty branch space, compact nesting and separation alone do not imply shrinking. -/
theorem doubled_not_shrinking (q : ℕ → ℕ) (a : ∀ i, Rotation (q i)) :
    ¬ (doubled q).Shrinks := by
  intro h
  have count := doubled_count q a
  rw [(doubled q).intersection h, Set.ncard_singleton] at count
  omega

/-- An explicit schedule with factors 2, 5, 6, 7, ... . -/
def schedule (i : ℕ) : ℕ := if i = 0 then 2 else i + 4

theorem schedule_valid (i : ℕ) : 2 ≤ schedule i := by
  unfold schedule
  split <;> omega

theorem schedule_unbounded (m : ℕ) : ∃ i, m < schedule i := by
  refine ⟨m + 1, ?_⟩
  simp [schedule]
  omega

/-- A particular branch exists, so the universal statements here have witnesses. -/
def reference (i : ℕ) : Rotation (schedule i) := unitRotation (schedule_valid i)

end R2D187.Model
