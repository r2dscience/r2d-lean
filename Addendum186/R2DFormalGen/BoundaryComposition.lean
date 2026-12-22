import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import R2DFormalGen.Continuation
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace R2DFormalGen.BoundaryComposition
open R2DFormalGen.Continuation

/-- Both local relations depend on the same enclosing context. It is retained
    at the composition cut and eliminated only after imposing joint agreement. -/
theorem shared_profile_exact {A H B J C E : Type}
    (R : E → A → H → B → Prop) (S : E → B → J → C → Prop)
    (a : A) (c : C) :
    (∃ e, Compose (Profile (R e)) (Profile (S e)) a c) ↔
    ∃ e b h j, R e a h b ∧ S e b j c := by
  constructor
  · rintro ⟨e,hcomp⟩
    obtain ⟨b,h,j,hr,hs⟩ := (compose_exact (R e) (S e) a c).mp hcomp
    exact ⟨e,b,h,j,hr,hs⟩
  · rintro ⟨e,b,h,j,hr,hs⟩
    exact ⟨e,(compose_exact (R e) (S e) a c).mpr ⟨b,h,j,hr,hs⟩⟩

/-- A read q of boundary distinctions is sufficient exactly if its fibers
    preserve the complete continuation relation. The resulting description
    does not use the identity of the forgotten distinction. -/
theorem sufficient_read_iff {A B Q : Type} (P : A → B → Prop) (q : A → Q) :
    (∀ a a', q a=q a' → SameContinuation P a a') ↔
      ∃ T : Q → B → Prop, ∀ a b, T (q a) b ↔ P a b := by
  constructor
  · intro hs
    refine ⟨fun r b => ∃ a', q a'=r ∧ P a' b, ?_⟩
    intro a b
    constructor
    · rintro ⟨a',he,hp⟩
      exact (hs a' a he b).mp hp
    · intro hp
      exact ⟨a,rfl,hp⟩
  · rintro ⟨T,ht⟩ a a' he b
    exact (ht a b).symm.trans ((by rw [he] : T (q a) b ↔ T (q a') b).trans (ht a' b))

/-- Continuation equality is the coarsest exact identification for all future
    tests. Every sufficient read must distinguish states with different profiles. -/
theorem necessary_distinction {A B Q : Type} (P : A → B → Prop) (q : A → Q)
    (hs : ∀ a a', q a=q a' → SameContinuation P a a') {a a' : A}
    (h : ¬ SameContinuation P a a') : q a ≠ q a' :=
  fun hq => h (hs a a' hq)

/-- If the enclosing native domain really is the disjoint dependent union of
    independent pairs over the shared class, the product/sum count follows.
    This type is an explicit hypothesis about the domain; it is not inferred
    merely from two marginal cardinalities. -/
theorem conditional_native_count {B : Type} [Fintype B] (H J : B → Type)
    [∀ b, Fintype (H b)] [∀ b, Fintype (J b)] :
    Fintype.card (Σ b : B, H b × J b) =
      ∑ b : B, Fintype.card (H b) * Fintype.card (J b) := by
  simp only [Fintype.card_sigma, Fintype.card_prod]

/-- Transfer a native count only across an explicit equivalence with the
    disjoint union of conditional products. This prevents counting descriptions
    as native alternatives. -/
theorem native_count_of_equiv {N B : Type} [Fintype N] [Fintype B]
    (H J : B → Type) [∀ b, Fintype (H b)] [∀ b, Fintype (J b)]
    (e : N ≃ (Σ b : B, H b × J b)) :
    Fintype.card N = ∑ b : B, Fintype.card (H b) * Fintype.card (J b) := by
  calc
    Fintype.card N = Fintype.card (Σ b : B, H b × J b) := Fintype.card_congr e
    _ = _ := conditional_native_count H J

/-- Finite conditional multiplicity composition. -/
def WeightedCompose {A B C : Type} [Fintype B]
    (P : A → B → Nat) (Q : B → C → Nat) (a : A) (c : C) : Nat :=
  ∑ b : B, P a b * Q b c

/-- Recursive weighted composition is associative. The native product
    hypothesis must hold at every cut for the numbers to count native realizations. -/
theorem weighted_assoc {A B C D : Type} [Fintype B] [Fintype C]
    (P : A → B → Nat) (Q : B → C → Nat) (R : C → D → Nat) (a : A) (d : D) :
    WeightedCompose (WeightedCompose P Q) R a d =
      WeightedCompose P (WeightedCompose Q R) a d := by
  simp only [WeightedCompose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A finite conjunction of lower/upper interval tests: mixed strict and
    closed bounds have the strict endpoint rule. -/
theorem eliminate_mixed_left (l u : ℝ) :
    (∃ x : ℝ, l < x ∧ x ≤ u) ↔ l < u := by
  constructor
  · rintro ⟨x,h1,h2⟩
    exact lt_of_lt_of_le h1 h2
  · intro h
    exact ⟨u,h,le_rfl⟩

theorem eliminate_mixed_right (l u : ℝ) :
    (∃ x : ℝ, l ≤ x ∧ x < u) ↔ l < u := by
  constructor
  · rintro ⟨x,h1,h2⟩
    exact lt_of_le_of_lt h1 h2
  · intro h
    exact ⟨l,le_rfl,h⟩

#print axioms shared_profile_exact
#print axioms sufficient_read_iff
#print axioms necessary_distinction
#print axioms conditional_native_count
#print axioms native_count_of_equiv
#print axioms weighted_assoc
#print axioms eliminate_mixed_left
#print axioms eliminate_mixed_right
end R2DFormalGen.BoundaryComposition
