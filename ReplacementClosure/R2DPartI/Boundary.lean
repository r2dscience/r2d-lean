import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Part I • Boundary, formal microstates and native counts

Appendix A.1, Definitions 1–8 and 10–17. The first argument X is a space
of candidate joint realizations. For peer domains Xₐ use the dependent
product (a : I) → Xₐ. The boundary supplies both admission and classification.
The classification is defined on admitted realizations only.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace R2D.PartI

variable {X M Y N : Type}

structure Boundary (X M : Type) where
  admits : X → Prop
  classify : {x : X // admits x} → M

/-- Cardinality of a class, including the empty class. -/
def fiberCount [Fintype X] (π : X → M) (i : M) : ℕ :=
  Fintype.card {x : X // π x = i}

/-- Only the single-valued classification and finite domains are used here. -/
theorem partition_count [Fintype X] [Fintype M] (π : X → M) :
    Fintype.card X = ∑ i, fiberCount π i := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv π), Fintype.card_sigma]
  rfl

namespace Boundary

abbrev Micro (B : Boundary X M) := {x : X // B.admits x}
abbrev Fiber (B : Boundary X M) (i : M) := {μ : B.Micro // B.classify μ = i}

def unrestricted (π : X → M) : Boundary X M :=
  ⟨fun _ => True, fun x => π x.val⟩

def equivalent (B : Boundary X M) (μ ν : B.Micro) : Prop :=
  B.classify μ = B.classify ν

theorem classification_equivalence (B : Boundary X M) : Equivalence B.equivalent :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩

/-- A.3 T2. Every microstate belongs to exactly one fiber. -/
theorem unique_class (B : Boundary X M) (μ : B.Micro) :
    ∃! i, B.classify μ = i :=
  ⟨B.classify μ, rfl, fun _ h => h.symm⟩

theorem disjoint_classes (B : Boundary X M) {i k : M} (hik : i ≠ k) (μ : B.Micro) :
    ¬ (B.classify μ = i ∧ B.classify μ = k) :=
  fun h => hik (h.1.symm.trans h.2)

/-- A readable change is a distinction between endpoint classifications.
No path or transition law is assigned to an individual microstate. -/
def readable (B : Boundary X M) (μ ν : B.Micro) : Prop :=
  B.classify μ ≠ B.classify ν

theorem readable_changes_joint (B : Boundary X M) {μ ν : B.Micro}
    (h : B.readable μ ν) : μ.val ≠ ν.val :=
  fun e => h (congrArg B.classify (Subtype.ext e))

/-- T1. The image of a fiber under a label permutation is exactly that fiber. -/
theorem permutes_fiber (B : Boundary X M) (σ : Equiv.Perm B.Micro)
    (preserves : ∀ μ, B.classify (σ μ) = B.classify μ) (i : M) (ν : B.Micro) :
    (∃ μ, B.classify μ = i ∧ σ μ = ν) ↔ B.classify ν = i := by
  constructor
  · rintro ⟨μ, h, rfl⟩
    exact (preserves μ).trans h
  · intro h
    obtain ⟨μ, rfl⟩ := σ.surjective ν
    exact ⟨μ, (preserves μ).symm.trans h, rfl⟩

variable [Fintype X]

/-- Definition 8. The cardinality of one fiber. -/
def W (B : Boundary X M) (i : M) : ℕ := fiberCount B.classify i

/-- Definition 10. No summation over macrostates occurs in this definition. -/
def theta (B : Boundary X M) : ℕ := Fintype.card B.Micro

theorem W_positive_iff (B : Boundary X M) (i : M) :
    0 < B.W i ↔ ∃ μ, B.classify μ = i := by
  unfold W fiberCount
  rw [Fintype.card_pos_iff]
  exact ⟨fun ⟨x⟩ => ⟨x.val, x.property⟩, fun ⟨x, h⟩ => ⟨⟨x, h⟩⟩⟩

/-- T1 in a form allowing a different type of labels. -/
theorem relabel [Fintype Y] (B : Boundary X M) (D : Boundary Y M)
    (σ : B.Micro ≃ D.Micro) (preserves : ∀ μ, D.classify (σ μ) = B.classify μ)
    (i : M) : B.W i = D.W i := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv σ (fun μ => by rw [preserves])

theorem unrestricted_W (π : X → M) (i : M) :
    (unrestricted π).W i = fiberCount π i := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.subtypeUnivEquiv (fun _ : X => trivial))
    (fun _ => Iff.rfl)

/-- T2. Addition follows from the partition, including any empty fibers. -/
theorem theta_eq_sum [Fintype M] (B : Boundary X M) :
    B.theta = ∑ i, B.W i := partition_count B.classify

theorem theta_all (B : Boundary X M) (h : ∀ x, B.admits x) :
    B.theta = Fintype.card X :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv h)

theorem theta_restricted (B : Boundary X M) {x : X} (h : ¬ B.admits x) :
    B.theta < Fintype.card X := Fintype.card_subtype_lt h

/-- Equality to the unrestricted count characterizes full compatibility. -/
theorem theta_full_iff (B : Boundary X M) :
    B.theta = Fintype.card X ↔ ∀ x, B.admits x := by
  refine ⟨fun h x => ?_, B.theta_all⟩
  by_contra hx
  exact (B.theta_restricted hx).ne h

/-- Axiom 5 supplies the Cartesian product as the joint domain.
Its cardinal arithmetic then follows for any finite, heterogeneous peers. -/
theorem compatible_product {I : Type} [Fintype I] {D : I → Type} [∀ a, Fintype (D a)]
    (B : Boundary ((a : I) → D a) M) :
    B.theta = ∏ a, Fintype.card (D a) ↔ ∀ x, B.admits x := by
  rw [← Fintype.card_pi]
  exact B.theta_full_iff

/-- The bound remains valid when the enclosing boundary excludes tuples. -/
theorem compatible_le_product {I : Type} [Fintype I] {D : I → Type} [∀ a, Fintype (D a)]
    (B : Boundary ((a : I) → D a) M) :
    B.theta ≤ ∏ a, Fintype.card (D a) := by
  rw [← Fintype.card_pi]
  exact Fintype.card_subtype_le _

/-- Definitions 13–15. Event indices and configuration slots are independent.
Repeated occurrences of the same possible realization are permitted. -/
structure Realization (B : Boundary X M) (Events Slots : Type) where
  occurs : Events → B.Micro
  occupies : Slots → B.Micro

namespace Realization
variable {B : Boundary X M} {E C : Type}

def nu [Fintype E] (r : B.Realization E C) (i : M) : ℕ :=
  fiberCount (B.classify ∘ r.occurs) i

def occupancy [Fintype C] (r : B.Realization E C) (i : M) : ℕ :=
  fiberCount (B.classify ∘ r.occupies) i

/-- A tied maximum is allowed. No unobserved tie-breaker is chosen. -/
def mode [Fintype C] (r : B.Realization E C) (i : M) : Prop :=
  ∀ j, r.occupancy j ≤ r.occupancy i

def modeChange [Fintype C] (r r' : B.Realization E C) (i k : M) : Prop :=
  r.mode i ∧ r'.mode k ∧ i ≠ k

omit [Fintype X] in
theorem nu_total [Fintype E] [Fintype M] (r : B.Realization E C) :
    Fintype.card E = ∑ i, r.nu i := partition_count (B.classify ∘ r.occurs)

omit [Fintype X] in
theorem occupancy_total [Fintype C] [Fintype M] (r : B.Realization E C) :
    Fintype.card C = ∑ i, r.occupancy i := partition_count (B.classify ∘ r.occupies)

theorem nu_requires_possible [Fintype E] (r : B.Realization E C) (i : M)
    (h : 0 < r.nu i) : 0 < B.W i := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp h
  exact (B.W_positive_iff i).mpr ⟨r.occurs e.val, e.property⟩

theorem occupancy_requires_possible [Fintype C] (r : B.Realization E C) (i : M)
    (h : 0 < r.occupancy i) : 0 < B.W i := by
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp h
  exact (B.W_positive_iff i).mpr ⟨r.occupies c.val, c.property⟩

/-- T10. A realization has exactly the native landscape of its boundary.
Realizations may even use count domains of different sizes. -/
def native (_r : B.Realization E C) : M → ℕ := B.W

theorem native_invariant {F D : Type} (r : B.Realization E C)
    (s : B.Realization F D) : r.native = s.native := rfl

end Realization
end Boundary

/-! ## T3–4. Boundary-indexed identity

A tagged state records which boundary defines it. This is the formal
representation of Axioms 1 and 4. The claims below do not assert that two
untagged sets or two numbers must differ, or that no isomorphism exists.
-/

namespace Indexed
variable {L : Type} (D : L → Type) {b c : L}

theorem states_distinct (h : b ≠ c) (x : D b) (y : D c) :
    (⟨b, x⟩ : Sigma D) ≠ ⟨c, y⟩ :=
  fun he => h (congrArg Sigma.fst he)

structure Count (L : Type) where
  owner : L
  value : ℕ

def count [Fintype X] (b : L) (B : Boundary X M) (i : M) : Count L :=
  ⟨b, B.W i⟩

theorem counts_distinct (h : b ≠ c) [Fintype X] [Fintype Y]
    (B : Boundary X M) (D' : Boundary Y N) (i : M) (j : N) :
    count b B i ≠ count c D' j :=
  fun he => h (congrArg Count.owner he)

theorem equal_numbers_distinct_counts (h : b ≠ c) [Fintype X] (B : Boundary X M) (i : M) :
    (count b B i).value = (count c B i).value ∧ count b B i ≠ count c B i :=
  ⟨rfl, counts_distinct h B B i i⟩

end Indexed
end R2D.PartI
