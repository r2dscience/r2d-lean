import R2D189.Coupling
import R2D189.Counts

/-!
# A common label across unequal classes

Number each class in an arbitrary order. The rank construction makes a
uniform label on every class, even when the class size and label count
do not divide one another. These estimates do not depend on the numbering.
-/

noncomputable section

open scoped Classical
open Finset

namespace R2D189

variable {Ω α : Type} [Fintype Ω]

/-- Arbitrary numbering of each nonempty or empty class. -/
def numberClass (X : Ω → α) (y : α) :
    {a // X a = y} ≃ Fin (Fintype.card {a // X a = y}) :=
  Fintype.equivFin _

/-- The first component supplies the class and its internal rank.
The second component is the fresh uniform site. -/
def label (X : Ω → α) (M : ℕ) (z : Ω × Fin M) : Fin M :=
  Coupling.rank (numberClass X (X z.1) ⟨z.1, rfl⟩) z.2

theorem label_class (X : Ω → α) (M : ℕ) (b : Ω) (u : Fin M)
    (y : α) (h : X b = y) :
    label X M (b, u) = Coupling.rank (numberClass X y ⟨b, h⟩) u := by
  subst y
  rfl

/-- Each label appears once per original class member in the extended
class, independently of the class size. -/
theorem label_fiber (X : Ω → α) (M : ℕ) (a : Ω) (r : Fin M) :
    Fintype.card {z : Ω × Fin M // X z.1 = X a ∧ label X M z = r} = size X a := by
  let e : {b // X b = X a} ≃ Fin (size X a) := numberClass X (X a)
  let E : {z : Ω × Fin M // X z.1 = X a ∧ label X M z = r} ≃
      {p : Fin (size X a) × Fin M // Coupling.rank p.1 p.2 = r} :=
    { toFun := fun z => ⟨(e ⟨z.val.1, z.property.1⟩, z.val.2),
        (label_class X M z.val.1 z.val.2 (X a) z.property.1).symm.trans z.property.2⟩
      invFun := fun p => ⟨((e.symm p.val.1).val, p.val.2), (e.symm p.val.1).property, by
        rw [label_class X M _ _ (X a) (e.symm p.val.1).property]
        change Coupling.rank (e (e.symm p.val.1)) p.val.2 = r
        rw [e.apply_symm_apply]
        exact p.property⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val (e.symm_apply_apply ⟨z.val.1, z.property.1⟩)) rfl
      right_inv := fun p => by
        apply Subtype.ext
        exact Prod.ext (e.apply_symm_apply p.val.1) rfl }
  rw [Fintype.card_congr E, Fintype.card_subtype]
  exact Coupling.fiber_card (size X a) M r

/-- At fixed original realization the possible refined labels have
small support, with the exact class size as denominator. -/
theorem label_forward (X : Ω → α) (M : ℕ) (z : Ω × Fin M) :
    ((univ.filter fun w : Ω × Fin M => w.1 = z.1).image
      (fun w => (X w.1, label X M w))).card * size X z.1 ≤ M + 2 * size X z.1 := by
  let j : Fin (size X z.1) := numberClass X (X z.1) ⟨z.1, rfl⟩
  let S := univ.image (Coupling.rank (M := M) j)
  refine le_trans ?_ (Coupling.forward_bound_mul (size X z.1) M j)
  apply Nat.mul_le_mul_right
  refine le_trans (card_le_card ?_) (card_image_le (s := S) (f := fun r => (X z.1, r)))
  intro p hp
  obtain ⟨⟨w, u⟩, hw, rfl⟩ := mem_image.mp hp
  have same : w = z.1 := (mem_filter.mp hw).2
  subst w
  exact mem_image.mpr ⟨Coupling.rank j u, mem_image.mpr ⟨u, mem_univ _, rfl⟩, rfl⟩

/-- For a fixed class and label, few original realizations are possible. -/
theorem label_backward (X : Ω → α) (M : ℕ) (z : Ω × Fin M) :
    ((univ.filter fun w : Ω × Fin M => (X w.1, label X M w) =
       (X z.1, label X M z)).image Prod.fst).card * M ≤ size X z.1 + 2 * M := by
  let e : {b // X b = X z.1} ≃ Fin (size X z.1) := numberClass X (X z.1)
  let S := univ.filter fun j : Fin (size X z.1) => ∃ u, Coupling.rank j u = label X M z
  refine le_trans ?_ (Coupling.backward_bound_mul (size X z.1) M (label X M z))
  apply Nat.mul_le_mul_right
  refine le_trans (card_le_card ?_) (card_image_le (s := S) (f := fun j => (e.symm j).val))
  intro b hb
  obtain ⟨⟨w, u⟩, hw, rfl⟩ := mem_image.mp hb
  obtain ⟨same, eq⟩ := Prod.mk.inj (mem_filter.mp hw).2
  refine mem_image.mpr ⟨e ⟨w, same⟩, mem_filter.mpr ⟨mem_univ _, u, ?_⟩, ?_⟩
  · exact (label_class X M w u (X z.1) same).symm.trans eq
  · exact congrArg Subtype.val (e.symm_apply_apply ⟨w, same⟩)

end R2D189
