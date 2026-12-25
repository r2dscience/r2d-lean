import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Addendum 204. When can the parts be recombined?

The receiver reports the current count and the two zero tests. No spatial
or linear structure is assumed. The codomain needs only a designated zero.
The whole group of comparisons can be noncommutative for one split.
-/

namespace R2D204.Replacement

variable {G R : Type*} [Group G] [Zero R]

/-- The counts vanish together exactly at the identity. -/
def JointZero (p q : G → R) : Prop :=
  ∀ g, p g = 0 ∧ q g = 0 ↔ g = 1

/-- Today's count, and the left and right continuations giving a zero. -/
def Profile (p : G → R) (x y : G) : Prop :=
  p x = p y ∧
  (∀ h, p (x * h) = 0 ↔ p (y * h) = 0) ∧
  (∀ h, p (h * x) = 0 ↔ p (h * y) = 0)

/-- The first reading can always be replaced by a pure first contribution. -/
def PureTest (p q : G → R) : Prop :=
  ∀ g, ∃ a, q a = 0 ∧ Profile p g a

/-- Each contribution separately meets the test. -/
def Pass (p q : G → R) : Prop := PureTest p q ∧ PureTest q p

/-- The internal direct product, with its identification of both counts.
Bijectivity states existence and uniqueness of a decomposition. -/
structure IsProduct (p q : G → R) (A B : Subgroup G) : Prop where
  left : ∀ a, a ∈ A ↔ q a = 0
  right : ∀ b, b ∈ B ↔ p b = 0
  commute : ∀ a b, a ∈ A → b ∈ B → Commute a b
  bijective : Function.Bijective (fun z : A × B => (z.1 : G) * (z.2 : G))
  counts : ∀ a b, a ∈ A → b ∈ B → p (a * b) = p a ∧ q (a * b) = q b

variable {p q : G → R} {A B : Subgroup G}

theorem JointZero.swap (hj : JointZero p q) : JointZero q p :=
  fun x => and_comm.trans (hj x)

theorem JointZero.identity (hj : JointZero p q) : p 1 = 0 ∧ q 1 = 0 :=
  (hj 1).mpr rfl

theorem PureTest.zero_profile (hp : PureTest p q) (hj : JointZero p q)
    {b : G} (hb : p b = 0) : Profile p b 1 := by
  obtain ⟨a, haq, ha⟩ := hp b
  have ha1 := (hj a).mp ⟨ha.1.symm.trans hb, haq⟩
  exact ha1 ▸ ha

/-- Subgroup structure is derived from the tests. -/
def zeroSubgroup (p q : G → R) (hj : JointZero p q) (hp : PureTest p q) :
    Subgroup G where
  carrier := {b | p b = 0}
  one_mem' := hj.identity.1
  mul_mem' := by
    intro x y hx hy
    exact ((hp.zero_profile hj hx).2.1 y).mpr (by rw [one_mul]; exact hy)
  inv_mem' := by
    intro x hx
    have h := ((hp.zero_profile hj hx).2.1 x⁻¹).mp (by rw [mul_inv_cancel]; exact hj.identity.1)
    rw [one_mul] at h
    exact h

theorem zeroSubgroup_mem (hj : JointZero p q) (hp : PureTest p q) (x : G) :
    x ∈ zeroSubgroup p q hj hp ↔ p x = 0 := Iff.rfl

theorem zero_disjoint (hj : JointZero p q)
    (hA : ∀ x, x ∈ A ↔ q x = 0) (hB : ∀ x, x ∈ B ↔ p x = 0) :
    Disjoint A B :=
  Subgroup.disjoint_def.mpr fun {x} hax hbx =>
    (hj x).mp ⟨(hB x).mp hbx, (hA x).mp hax⟩

/-- Both residuals after cancellation are in the zero class. -/
theorem Profile.residuals (hj : JointZero p q)
    {g a : G} (ha : Profile p g a) : p (g * a⁻¹) = 0 ∧ p (a⁻¹ * g) = 0 := by
  exact ⟨(ha.2.1 a⁻¹).mpr (by rw [mul_inv_cancel]; exact hj.identity.1),
         (ha.2.2 a⁻¹).mpr (by rw [inv_mul_cancel]; exact hj.identity.1)⟩

theorem PureTest.decompose (hp : PureTest p q) (hj : JointZero p q)
    (hA : ∀ x, x ∈ A ↔ q x = 0) (hB : ∀ x, x ∈ B ↔ p x = 0) :
    ∀ g, ∃ a b, a ∈ A ∧ b ∈ B ∧ g = a * b := by
  intro g
  obtain ⟨a, haq, h⟩ := hp g
  exact ⟨a, a⁻¹ * g, (hA a).mpr haq, (hB _).mpr (h.residuals hj).2,
    (mul_inv_cancel_left a g).symm⟩

/-- Each factor pair fixes its unique first substitute. -/
theorem PureTest.pair_profile (hp : PureTest p q) (hj : JointZero p q)
    (hA : ∀ x, x ∈ A ↔ q x = 0) (hB : ∀ x, x ∈ B ↔ p x = 0)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) : Profile p (a * b) a := by
  obtain ⟨a', ha'q, h⟩ := hp (a * b)
  have hz : p (a⁻¹ * a') = 0 :=
    (h.2.2 a⁻¹).mp (by rw [inv_mul_cancel_left]; exact (hB _).mp hb)
  have ha' : a' ∈ A := (hA _).mpr ha'q
  have h1 : a⁻¹ * a' = 1 := (hj _).mp ⟨hz, (hA _).mp (A.mul_mem (A.inv_mem ha) ha')⟩
  rw [← inv_mul_eq_one.mp h1] at h
  exact h

theorem PureTest.normal (hp : PureTest p q) (hj : JointZero p q)
    (hA : ∀ x, x ∈ A ↔ q x = 0) (hB : ∀ x, x ∈ B ↔ p x = 0) :
    B.Normal := by
  constructor
  intro n hn g
  obtain ⟨a, b, ha, hb, rfl⟩ := hp.decompose hj hA hB g
  have hg := hp.pair_profile hj hA hB ha hb
  have hgn := hp.pair_profile hj hA hB ha (B.mul_mem hb hn)
  apply (hB _).mpr
  rw [mul_assoc a b n]
  apply (hgn.2.1 _).mpr
  exact (hg.2.1 _).mp (by rw [mul_inv_cancel]; exact hj.identity.1)

/-- The forward direction constructs both factors and their product. -/
theorem Pass.product (h : Pass p q) (hj : JointZero p q) :
    IsProduct p q (zeroSubgroup q p hj.swap h.2) (zeroSubgroup p q hj h.1) := by
  have hA := zeroSubgroup_mem hj.swap h.2
  have hB := zeroSubgroup_mem hj h.1
  have hAB := zero_disjoint hj hA hB
  have nB := h.1.normal hj hA hB
  have nA := h.2.normal hj.swap hB hA
  have comm := Subgroup.commute_of_normal_of_disjoint _ _ nA nB hAB
  refine ⟨hA, hB, comm, ⟨Subgroup.mul_injective_of_disjoint hAB, ?_⟩, ?_⟩
  · intro g
    obtain ⟨a, b, ha, hb, hg⟩ := h.1.decompose hj hA hB g
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hg.symm⟩
  · intro a b ha hb
    refine ⟨(h.1.pair_profile hj hA hB ha hb).1, ?_⟩
    rw [(comm a b ha hb).eq]
    exact (h.2.pair_profile hj.swap hB hA hb ha).1

theorem IsProduct.reconstruct (d : IsProduct p q A B) (g : G) :
    ∃ a b, a ∈ A ∧ b ∈ B ∧ g = a * b ∧ g = b * a := by
  obtain ⟨⟨a,b⟩,hab⟩ := d.bijective.2 g
  exact ⟨a,b,a.property,b.property,hab.symm,
    hab.symm.trans (d.commute a b a.property b.property).eq⟩

theorem IsProduct.unique (d : IsProduct p q A B) {a b c e : G}
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (he : e ∈ B) (h : a * b = c * e) :
    a = c ∧ b = e := by
  have h' : ((⟨a, ha⟩, ⟨b, hb⟩) : A × B) = (⟨c,hc⟩, ⟨e,he⟩) :=
    d.bijective.1 h
  exact ⟨congrArg (fun z : A × B => (z.1 : G)) h',
         congrArg (fun z : A × B => (z.2 : G)) h'⟩

theorem IsProduct.interchange (d : IsProduct p q A B) {a b c e : G}
    (hb : b ∈ B) (hc : c ∈ A) :
    a * b * (c * e) = a * c * (b * e) := by
  rw [← mul_assoc, mul_assoc a b, ← (d.commute c b hc hb).eq, ← mul_assoc, mul_assoc]

/-- The inverse of this isomorphism supplies the two projected marks. -/
noncomputable def IsProduct.combine (d : IsProduct p q A B) : (A × B) ≃* G :=
  MulEquiv.ofBijective
    (show (A × B) →* G from
      { toFun := fun z => (z.1 : G) * (z.2 : G)
        map_one' := one_mul (1 : G)
        map_mul' := fun x y => (d.interchange x.2.property y.1.property).symm })
    d.bijective

theorem IsProduct.combine_apply (d : IsProduct p q A B) (a : A) (b : B) :
    d.combine (a,b) = (a : G) * (b : G) := rfl

/-- The test recovers all later counts, including nonzero values. -/
theorem IsProduct.later (d : IsProduct p q A B)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) (g : G) :
    (p (a * b * g) = p (a * g) ∧ p (g * (a * b)) = p (g * a)) ∧
    (q (a * b * g) = q (b * g) ∧ q (g * (a * b)) = q (g * b)) := by
  obtain ⟨c,e,hc,he,rfl,_⟩ := d.reconstruct g
  have hright := d.counts _ _ (A.mul_mem ha hc) (B.mul_mem hb he)
  have hleft := d.counts _ _ (A.mul_mem hc ha) (B.mul_mem he hb)
  rw [d.interchange hb hc, d.interchange he ha]
  refine ⟨⟨hright.1.trans ?_, hleft.1.trans ?_⟩, hright.2.trans ?_, hleft.2.trans ?_⟩
  · rw [← mul_assoc]
    exact (d.counts _ _ (A.mul_mem ha hc) he).1.symm
  · rw [mul_assoc c, ← (d.commute a e ha he).eq, ← mul_assoc]
    exact (d.counts _ _ (A.mul_mem hc ha) he).1.symm
  · rw [← mul_assoc b, ← (d.commute c b hc hb).eq, mul_assoc]
    exact (d.counts _ _ hc (B.mul_mem hb he)).2.symm
  · rw [mul_assoc c]
    exact (d.counts _ _ hc (B.mul_mem he hb)).2.symm

theorem IsProduct.pass (d : IsProduct p q A B) : Pass p q := by
  constructor
  · intro g
    obtain ⟨a,b,ha,hb,rfl,_⟩ := d.reconstruct g
    exact ⟨a, (d.left _).mp ha, (d.counts _ _ ha hb).1,
      fun x => iff_of_eq (congrArg (· = 0) (d.later ha hb x).1.1),
      fun x => iff_of_eq (congrArg (· = 0) (d.later ha hb x).1.2)⟩
  · intro g
    obtain ⟨a,b,ha,hb,rfl,_⟩ := d.reconstruct g
    exact ⟨b, (d.right _).mp hb, (d.counts _ _ ha hb).2,
      fun x => iff_of_eq (congrArg (· = 0) (d.later ha hb x).2.1),
      fun x => iff_of_eq (congrArg (· = 0) (d.later ha hb x).2.2)⟩

/-- The criterion for independent recombination, in both directions. -/
theorem test_iff_product (hj : JointZero p q) :
    Pass p q ↔ ∃ A B, IsProduct p q A B :=
  ⟨fun h => ⟨_, _, h.product hj⟩, fun ⟨_, _, h⟩ => h.pass⟩

theorem IsProduct.normal (d : IsProduct p q A B) (hj : JointZero p q) :
    A.Normal ∧ B.Normal :=
  ⟨d.pass.2.normal hj.swap d.right d.left, d.pass.1.normal hj d.left d.right⟩

/-- The same nonidentity mark cannot lie at a pole of both comparisons. -/
def Transverse (p q r s : G → R) : Prop :=
  ∀ x, (p x = 0 ∨ q x = 0) → (r x = 0 ∨ s x = 0) → x = 1

theorem IsProduct.transverse_disjoint {C D : Subgroup G} {r s : G → R}
    (d : IsProduct p q A B) (d' : IsProduct r s C D) (ht : Transverse p q r s) :
    Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D := by
  simp only [Subgroup.disjoint_def, d.left, d.right, d'.left, d'.right]
  exact ⟨fun {x} h k => ht x (.inr h) (.inr k), fun {x} h k => ht x (.inr h) (.inl k),
         fun {x} h k => ht x (.inl h) (.inr k), fun {x} h k => ht x (.inl h) (.inl k)⟩

/-- Commutativity is a consequence of two transverse tests. -/
theorem transverse_commute {r s : G → R}
    (hj : JointZero p q) (hk : JointZero r s)
    (hp : Pass p q) (hr : Pass r s) (ht : Transverse p q r s) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨A,B,d⟩ := (test_iff_product hj).mp hp
  obtain ⟨C,D,d'⟩ := (test_iff_product hk).mp hr
  obtain ⟨nA,nB⟩ := d.normal hj
  obtain ⟨nC,nD⟩ := d'.normal hk
  obtain ⟨hac,had,hbc,hbd⟩ := d.transverse_disjoint d' ht
  intro x y
  obtain ⟨a,b,ha,hb,rfl,_⟩ := d.reconstruct x
  obtain ⟨c,e,hc,he,rfl,_⟩ := d'.reconstruct y
  have ac := Subgroup.commute_of_normal_of_disjoint A C nA nC hac a c ha hc
  have ae := Subgroup.commute_of_normal_of_disjoint A D nA nD had a e ha he
  have bc := Subgroup.commute_of_normal_of_disjoint B C nB nC hbc b c hb hc
  have be := Subgroup.commute_of_normal_of_disjoint B D nB nD hbd b e hb he
  exact ((ac.mul_right ae).mul_left (bc.mul_right be)).eq

end R2D204.Replacement
