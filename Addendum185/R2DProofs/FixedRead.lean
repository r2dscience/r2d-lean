import R2DPartI.Boundary
import R2DPartI.Carry
import Mathlib.Data.Set.Finite.Range

/-!
# Capacity of the attained state classification

All the requested readings in a profile act on the same admitted
realization. A previously accumulated path, an external counter or any
additional comparison input is available here only if the fixed state
already determines it. Codomains and the family of tasks can be infinite.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.FixedRead
open R2D.PartI R2D.PartI.Carry
variable {A Y Z X M : Type}

private theorem onto (f : A → Y) : Function.Surjective (Set.rangeFactorization f) := by
  rintro ⟨y,x,rfl⟩
  exact ⟨x,rfl⟩

/-- A decoder on attained labels is onto precisely the output range. -/
theorem factor (p : A → Y) (q : A → Z) (h : Determines p q) :
    ∃ f : Set.range p → Set.range q, Function.Surjective f ∧
      ∀ a, f (Set.rangeFactorization p a) = Set.rangeFactorization q a := by
  obtain ⟨d,e⟩ := h
  have mem (y : Set.range p) : d y ∈ Set.range q := by
    obtain ⟨a,rfl⟩ := onto p y
    exact ⟨a,(e a).symm⟩
  let f : Set.range p → Set.range q := fun y => ⟨d y,mem y⟩
  have c (a : A) : f (Set.rangeFactorization p a) = Set.rangeFactorization q a :=
    Subtype.ext (e a)
  refine ⟨f,?_,c⟩
  intro z
  obtain ⟨a,rfl⟩ := onto q z
  exact ⟨_,c a⟩

/-- Only the range of the retained reading needs to be finite. -/
theorem finite_outputs (p : A → Y) (q : A → Z) (h : Determines p q)
    (hp : Finite (Set.range p)) : Finite (Set.range q) := by
  obtain ⟨f,t,_⟩ := factor p q h
  exact Finite.of_surjective f t

variable [Fintype A] [Fintype X]

/-- Number of outputs reached on the fixed domain. -/
def count (q : A → Y) := Fintype.card (Set.range q)

theorem monotone (p : A → Y) (q : A → Z) (h : Determines p q) : count q ≤ count p := by
  obtain ⟨f,t,_⟩ := factor p q h
  exact Fintype.card_le_of_surjective f t

theorem equality_iff (p : A → Y) (q : A → Z) (h : Determines p q) :
    count q = count p ↔ Determines q p := by
  refine ⟨fun e => ?_,fun g => le_antisymm (monotone _ _ h) (monotone _ _ g)⟩
  obtain ⟨f,t,u⟩ := factor p q h
  have inj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨t,e.symm⟩).1
  apply (determines_iff _ _).mpr
  intro a b k
  have eq : f (Set.rangeFactorization p a) = f (Set.rangeFactorization p b) := by
    rw [u a,u b]
    exact Subtype.ext k
  exact congrArg Subtype.val (inj eq)

/-- One-state capacity in attained macrostate labels. -/
def capacity (B : Boundary X M) : ℕ := count B.classify

def index (B : Boundary X M) (x : B.Micro) : Fin (capacity B) :=
  Fintype.equivFin (Set.range B.classify) (Set.rangeFactorization B.classify x)

theorem index_eq (B : Boundary X M) (x y : B.Micro) :
    index B x = index B y ↔ B.classify x = B.classify y := by
  unfold index
  exact (Fintype.equivFin (Set.range B.classify)).injective.eq_iff.trans Subtype.ext_iff

theorem index_onto (B : Boundary X M) : Function.Surjective (index B) :=
  (Fintype.equivFin _).surjective.comp (onto B.classify)

theorem le_theta (B : Boundary X M) : capacity B ≤ B.theta :=
  Fintype.card_range_le B.classify

theorem bound (B : Boundary X M) (q : B.Micro → Y) (h : Determines B.classify q) :
    count q ≤ capacity B := monotone _ _ h

theorem tight (B : Boundary X M) :
    Determines B.classify (index B) ∧ count (index B) = capacity B := by
  have h := (determines_iff B.classify (index B)).mpr (fun x y => (index_eq B x y).mpr)
  exact ⟨h,(equality_iff _ _ h).mpr ((determines_iff _ _).mpr fun x y => (index_eq B x y).mp)⟩

/-- All tasks evaluated on one and the same state. -/
theorem profile {I : Type} {V : I → Type} (B : Boundary X M)
    (q : (i : I) → B.Micro → V i) (h : ∀ i, Determines B.classify (q i)) :
    count (fun x => fun i => q i x) ≤ capacity B := by
  apply bound
  exact (determines_iff _ _).mpr fun x y e =>
    funext fun i => (determines_iff _ _).mp (h i) x y e

theorem split (B : Boundary X M) (q : B.Micro → Y) (h : capacity B < count q) :
    ∃ x y : B.Micro, B.equivalent x y ∧ q x ≠ q y := by
  by_contra! bad
  exact (not_le.mpr h) (bound B q ((determines_iff _ _).mpr bad))

/-- A strict refinement preserves every old distinction and creates at
least one new one. Comparing cardinalities alone is insufficient. -/
theorem refinement (B : Boundary X M) (q : B.Micro → Y) (h : Determines q B.classify) :
    capacity B < count q ↔ ∃ x y : B.Micro, B.equivalent x y ∧ q x ≠ q y := by
  refine ⟨split _ _,?_⟩
  rintro ⟨x,y,e,d⟩
  have k : count B.classify ≤ count q := monotone q B.classify h
  exact lt_of_le_of_ne k fun eq =>
    d ((determines_iff _ _).mp ((equality_iff _ _ h).mp eq) x y e)

/-- Capacity counts exactly the positive multiplicity classes. -/
theorem support (B : Boundary X M) : Set.range B.classify = {i | 0 < B.W i} :=
  Set.ext fun i => (B.W_positive_iff i).symm

/-- Consider every finite family of inputs that can be separated by a
task readable from p. No finiteness of the underlying domain is assumed. -/
def Ceiling {D : Type} (p : D → M) (n : ℕ) : Prop :=
  ∀ (Y : Type) (q : D → Y), Determines p q →
    ∀ (k : ℕ) (s : Fin k → D), Function.Injective (q ∘ s) → k ≤ n

theorem ceiling_of_range {D : Type} (p : D → M) [Fintype (Set.range p)] :
    Ceiling p (Fintype.card (Set.range p)) := by
  intro Y q h k s t
  have inj : Function.Injective (Set.rangeFactorization p ∘ s) := by
    intro i j e
    exact t ((determines_iff _ _).mp h _ _ (congrArg Subtype.val e))
  simpa using Fintype.card_le_of_injective _ inj

/-- Capacity is the least bound valid across all finite comparisons
whose distinguishing outputs factor through this one state. -/
theorem ceiling_iff (B : Boundary X M) (n : ℕ) :
    Ceiling B.classify n ↔ capacity B ≤ n := by
  constructor
  · intro h
    obtain ⟨s,e⟩ := (index_onto B).hasRightInverse
    exact h _ (index B) (tight B).1 _ s (fun _ _ a =>
      (e _).symm.trans (a.trans (e _)))
  · intro h Y q d k s t
    exact (ceiling_of_range B.classify _ q d k s t).trans h

/-- The finite classification requirement can be characterized by
testing arbitrary finite comparisons, even for an infinite candidate
domain or infinitely many possible task types. -/
theorem finite_iff {D : Type} (p : D → M) :
    (∃ n, Ceiling p n) ↔ Finite (Set.range p) := by
  constructor
  · rintro ⟨n,h⟩
    by_contra a
    haveI : Infinite (Set.range p) := not_finite_iff_infinite.mp a
    let u := Infinite.natEmbedding (Set.range p)
    obtain ⟨s,e⟩ := (onto p).hasRightInverse
    let g : Fin (n+1) → D := fun i => s (u i.val)
    have b : Function.Injective (p ∘ g) := by
      intro i j eq
      have c : u i.val = u j.val :=
        (e _).symm.trans ((Subtype.ext eq).trans (e _))
      exact Fin.ext (u.injective c)
    exact Nat.not_succ_le_self n (h _ p ((determines_iff _ _).mpr (fun _ _ e => e)) _ g b)
  · intro h
    letI := Fintype.ofFinite (Set.range p)
    exact ⟨_,ceiling_of_range p⟩

/-- The abstract Boundary type has no finite-domain field. Its fiber
types still make sense when the native finite-domain W API does not. -/
def twoEach : Boundary (ℕ × Bool) ℕ := Boundary.unrestricted Prod.fst

def fiberPair (i : ℕ) : twoEach.Fiber i ≃ Bool where
  toFun x := x.val.val.2
  invFun b := ⟨⟨(i,b),trivial⟩,rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

/-- Exactly two realizations per label do not bound the number of labels. -/
theorem small_fibers :
    (∀ i, Finite (twoEach.Fiber i)) ∧ ¬ ∃ n, Ceiling twoEach.classify n := by
  refine ⟨fun i => Finite.of_equiv Bool (fiberPair i).symm,?_⟩
  rw [finite_iff]
  have s : Function.Surjective twoEach.classify := fun i => ⟨⟨(i,true),trivial⟩,rfl⟩
  rw [Set.range_eq_univ.mpr s]
  exact Set.infinite_univ

end R2D.Proofs.FixedRead
