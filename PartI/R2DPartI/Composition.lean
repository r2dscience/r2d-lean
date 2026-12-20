import R2DPartI.Boundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recursive composition of classified peer landscapes

A peer contributes its multiplicity at the class requested by the enclosing
boundary. The boundary on tuples of classes is supplied first. An excluded
tuple contributes nothing. For an admitted tuple, this construction assumes
all choices inside its specified peer fibers can coexist. Finer restrictions
would require an admission predicate on those choices as well.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace R2D.PartI.Composition

variable {I N : Type} {X M : I → Type}
    (B : (a : I) → Boundary (X a) (M a))
    (C : Boundary ((a : I) → M a) N)

/-- Counting witnesses for one specified tuple of peer classes. -/
abbrev Witness (x : (a : I) → M a) := (a : I) → (B a).Fiber (x a)

/-- A realization first satisfies the enclosing restriction. The witness
records the multiplicity associated with that admitted tuple. -/
abbrev Expanded := (u : C.Micro) × Witness B u.val

/-- The readable class at the next level is supplied by C alone. -/
def next : Boundary (Expanded B C) N :=
  Boundary.unrestricted (fun e => C.classify e.fst)

def regroup (j : N) :
    {e : Expanded B C // C.classify e.fst = j} ≃
      ((u : C.Fiber j) × Witness B u.val.val) where
  toFun e := ⟨⟨e.val.fst, e.property⟩, e.val.snd⟩
  invFun p := ⟨⟨p.fst.val, p.snd⟩, p.fst.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [∀ a, Fintype (X a)] [∀ a, Fintype (M a)]

/-- The sum of compatible products is the cardinality of the new fiber. -/
theorem sum_products (j : N) :
    (next B C).W j = ∑ u : C.Fiber j, ∏ a, (B a).W (u.val.val a) := by
  rw [next, Boundary.unrestricted_W, fiberCount,
    Fintype.card_congr (regroup B C j), Fintype.card_sigma]
  exact Fintype.sum_congr _ _ fun _ => Fintype.card_pi

/-- Addition over the full set of permitted class tuples. -/
theorem total (B : (a : I) → Boundary (X a) (M a)) :
    (next B C).theta = ∑ u : C.Micro, ∏ a, (B a).W (u.val a) := by
  rw [Boundary.theta_all _ (fun _ => trivial), Fintype.card_sigma]
  exact Fintype.sum_congr _ _ fun _ => Fintype.card_pi

theorem filtered :
    (next B C).theta =
      ∑ x ∈ Finset.univ.filter C.admits, ∏ a, (B a).W (x a) := by
  rw [total]
  exact (Finset.sum_subtype (p := C.admits) (Finset.univ.filter C.admits) (fun x => by simp) (fun x => ∏ a, (B a).W (x a))).symm

/-- A second use of the product rule, now for already classified peers. -/
theorem full (all : ∀ x, C.admits x) :
    (next B C).theta = ∏ a, (B a).theta := by
  rw [filtered, Finset.filter_true_of_mem (fun x _ => all x)]
  simp_rw [Boundary.theta_eq_sum]
  exact (Fintype.prod_sum fun a i => (B a).W i).symm

/-- Restricting tuples can only decrease the total. The inequality need
not be strict if every removed tuple already has weight zero. -/
theorem restricted :
    (next B C).theta ≤ ∏ a, (B a).theta := by
  rw [filtered]
  simp_rw [Boundary.theta_eq_sum]
  rw [Fintype.prod_sum (fun a i => (B a).W i)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end R2D.PartI.Composition
