import R2D204.Product
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Recombination when two extraction rules are available

Check only that cancelling equal outputs restores the identity, on both sides.
For repeatable complementary rules this is equivalent to being the two
homomorphic coordinates with exact reconstruction and full pair recovery.
-/

namespace R2D204.Replacement

variable {G R : Type*} [Group G] [Zero R]

theorem IsProduct.card {p q : G → R} {A B : Subgroup G} (d : IsProduct p q A B)
    [Fintype G] [Fintype A] [Fintype B] :
    Fintype.card G = Fintype.card A * Fintype.card B :=
  (Fintype.card_congr d.combine.toEquiv).symm.trans (Fintype.card_prod A B)

structure Repeatable (E F : G → G) : Prop where
  first : ∀ g, E (E g) = E g
  second : ∀ g, F (F g) = F g
  left : ∀ g, F (E g) = 1
  right : ∀ g, E (F g) = 1
  joint : ∀ g, E g = 1 ∧ F g = 1 ↔ g = 1

/-- Inverses represent changes of reference in the comparison group. -/
def CancelTest (E : G → G) : Prop :=
  ∀ x y, E x = E y → E (x * y⁻¹) = 1 ∧ E (y⁻¹ * x) = 1

/-- Independent reconstruction with the given rules as the two coordinates.
The final clause allows two different inputs to supply the two pure parts. -/
structure Reassembles (E F : G → G) : Prop where
  first_mul : ∀ x y, E (x * y) = E x * E y
  second_mul : ∀ x y, F (x * y) = F x * F y
  recover : ∀ x, E x * F x = x
  reverse : ∀ x, F x * E x = x
  pair : ∀ x y, E (E x * F y) = E x ∧ F (E x * F y) = F y

variable {E F : G → G}

theorem Repeatable.swap (h : Repeatable E F) : Repeatable F E :=
  ⟨h.second, h.first, h.right, h.left, fun g => and_comm.trans (h.joint g)⟩

/-- Any map preserving multiplication between groups passes the inverse test. -/
theorem cancel_of_mul (h : ∀ x y, E (x * y) = E x * E y) : CancelTest E := by
  intro x y hxy
  have e1 : E 1 = 1 := mul_left_cancel (a := E 1) (by rw [← h, one_mul, mul_one])
  rw [h, h, hxy, ← h, ← h, mul_inv_cancel, inv_mul_cancel, e1]
  exact ⟨rfl, rfl⟩

theorem CancelTest.zeros (he : CancelTest E) {x y : G} (hx : E x = 1) (hy : E y = 1) :
    E (x * y⁻¹) = 1 ∧ E (y⁻¹ * x) = 1 :=
  he x y (hx.trans hy.symm)

theorem CancelTest.transfer (he : CancelTest E) {x y : G} (hxy : E x = E y) (g : G) :
    (E (x * g) = 1 → E (y * g) = 1) ∧ (E (g * x) = 1 → E (g * y) = 1) := by
  obtain ⟨h₁,h₂⟩ := he _ _ hxy
  constructor
  · intro hz
    have z := (he.zeros hz h₁).2
    rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at z
  · intro hz
    have z := (he.zeros hz h₂).1
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right] at z

/-- Change notation for the output identity from 1 to 0 to apply the
count theorem to full retained marks. No numerical coding is required. -/
def mark (E : G → G) (x : G) : Additive G := Additive.ofMul (E x)

theorem Repeatable.pure_test (h : Repeatable E F) (he : CancelTest E) :
    PureTest (mark E) (mark F) := by
  intro g
  have fw := he.transfer (h.first g).symm
  have bw := he.transfer (h.first g)
  refine ⟨E g, ?_, ?_, ?_, ?_⟩
  · exact h.left g
  · exact (h.first g).symm
  · exact fun x => ⟨(fw x).1, (bw x).1⟩
  · exact fun x => ⟨(fw x).2, (bw x).2⟩

theorem Repeatable.product (h : Repeatable E F) (he : CancelTest E) (hf : CancelTest F) :
    ∃ A B, IsProduct (mark E) (mark F) A B := by
  have hj : JointZero (mark E) (mark F) := h.joint
  exact (test_iff_product hj).mp ⟨h.pure_test he, h.swap.pure_test hf⟩

theorem Repeatable.reassembles (h : Repeatable E F) (he : CancelTest E) (hf : CancelTest F) :
    Reassembles E F := by
  obtain ⟨A,B,d⟩ := h.product he hf
  have ae (x : G) : E x ∈ A := (d.left _).mpr (h.left x)
  have bf (x : G) : F x ∈ B := (d.right _).mpr (h.right x)
  have recov (x : G) : E x * F x = x := by
    have hx : E x * ((E x)⁻¹ * x) = x * (F x)⁻¹ * F x := by
      rw [mul_inv_cancel_left, inv_mul_cancel_right]
    have hB : (E x)⁻¹ * x ∈ B := (d.right _).mpr (he _ _ (h.first x).symm).2
    have hA : x * (F x)⁻¹ ∈ A := (d.left _).mpr (hf _ _ (h.second x).symm).1
    rw [(d.unique (ae x) hB hA (bf x) hx).1, inv_mul_cancel_right]
  have mul (x y : G) : E (x*y) = E x * E y ∧ F (x*y) = F x * F y := by
    apply d.unique (ae _) (bf _) (A.mul_mem (ae x) (ae y)) (B.mul_mem (bf x) (bf y))
    rw [← d.interchange (bf x) (ae y), recov, recov, recov]
  refine ⟨fun x y => (mul x y).1, fun x y => (mul x y).2, recov, ?_, ?_⟩
  · intro x
    rw [← (d.commute _ _ (ae x) (bf x)).eq, recov]
  · intro x y
    rw [(mul _ _).1, (mul _ _).2, h.first, h.right, h.left, h.second, mul_one, one_mul]
    exact ⟨rfl, rfl⟩

/-- Exact criterion for already specified, repeatable extractions. -/
theorem cancel_iff_reassembles (h : Repeatable E F) :
    (CancelTest E ∧ CancelTest F) ↔ Reassembles E F :=
  ⟨fun hh => h.reassembles hh.1 hh.2,
   fun d => ⟨cancel_of_mul d.first_mul, cancel_of_mul d.second_mul⟩⟩

theorem Reassembles.determined (h : Reassembles E F) {x y : G} :
    x = y ↔ E x = E y ∧ F x = F y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    exact (h.recover x).symm.trans ((congrArg₂ (· * ·) h₁ h₂).trans (h.recover y))

theorem Reassembles.pairs_cover (h : Reassembles E F) :
    Function.Bijective (fun x : G =>
      (⟨E x, x, rfl⟩, ⟨F x, x, rfl⟩) : G → Set.range E × Set.range F) := by
  constructor
  · intro x y hxy
    exact h.determined.mpr
      ⟨congrArg (fun z : Set.range E × Set.range F => (z.1 : G)) hxy,
       congrArg (fun z : Set.range E × Set.range F => (z.2 : G)) hxy⟩
  · rintro ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩
    exact ⟨E x * F y, Prod.ext (Subtype.ext (h.pair x y).1) (Subtype.ext (h.pair x y).2)⟩

theorem Reassembles.card (h : Reassembles E F)
    [Fintype G] [Fintype (Set.range E)] [Fintype (Set.range F)] :
    Fintype.card G = Fintype.card (Set.range E) * Fintype.card (Set.range F) :=
  (Fintype.card_congr (Equiv.ofBijective _ h.pairs_cover)).trans (Fintype.card_prod _ _)

end R2D204.Replacement
