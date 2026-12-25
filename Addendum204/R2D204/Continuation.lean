import R2D204.Product

/-!
# Counts in a two-sided context

The two one-sided zero lists suffice even if the enclosing comparison later
inserts the mark between two arbitrary changes of reference.
-/
namespace R2D204.Replacement

variable {G R : Type*} [Group G] [Zero R]
  {p q : G → R} {A B : Subgroup G}

theorem IsProduct.context (d : IsProduct p q A B)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (h k : G) :
    p (h * (a * b) * k) = p (h * a * k) ∧
    q (h * (a * b) * k) = q (h * b * k) := by
  obtain ⟨c,e,hc,he,rfl,_⟩ := d.reconstruct h
  have z := d.later (A.mul_mem hc ha) (B.mul_mem he hb) k
  rw [d.interchange he ha]
  constructor
  · have l := (d.later (A.mul_mem hc ha) he k).1.1
    rw [mul_assoc c e a, ← (d.commute a e ha he).eq, ← mul_assoc c a e]
    exact z.1.1.trans l.symm
  · rw [mul_assoc c e b]
    exact z.2.1.trans (d.later hc (B.mul_mem he hb) k).2.1.symm

theorem Pass.all_continuations (h : Pass p q) (hj : JointZero p q) (g : G) :
    ∃ a b, q a = 0 ∧ p b = 0 ∧ a * b = g ∧
      ∀ l r, p (l * g * r) = p (l * a * r) ∧ q (l * g * r) = q (l * b * r) := by
  obtain ⟨A,B,d⟩ := (test_iff_product hj).mp h
  obtain ⟨a,b,ha,hb,rfl,_⟩ := d.reconstruct g
  exact ⟨a,b,(d.left a).mp ha,(d.right b).mp hb,rfl,d.context ha hb⟩

end R2D204.Replacement
