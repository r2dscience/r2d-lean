import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Addendum 204. Orientation of a continuous signed reading

The topological hypotheses are explicit. The first argument joins two pairs
using three preconnected slices and a common transverse vector. The second
fixes the sign on both determinant regions from the square identity and the
attainment of both signs. The determinant and the relation of independence
can be supplied in any coordinates.
-/

namespace R2D204.Orientation

open Set

section Signs

variable {X : Type*} [TopologicalSpace X] {Y : X → ℝ}

/-- A positive reading stays positive on a preconnected region of nonzero readings. -/
theorem positive_along {s : Set X} (hs : IsPreconnected s) (hc : ContinuousOn Y s)
    (hnz : ∀ p ∈ s, Y p ≠ 0) {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) (hp : 0 < Y a) : 0 < Y b := by
  by_contra! hle
  obtain ⟨p, h, hz⟩ := hs.intermediate_value hb ha hc
    (show (0 : ℝ) ∈ Icc (Y b) (Y a) from ⟨hle, hp.le⟩)
  exact hnz p h hz

end Signs

section Pairs

variable {V : Type*} [TopologicalSpace V] {I : V → V → Prop} {Y : V × V → ℝ}

/-- If the continuous reading vanishes exactly on dependent pairs, opposite
signs require separation of the independent pairs. -/
theorem independent_pairs_not_preconnected
    (hc : Continuous Y) (hnz : ∀ a b, Y (a, b) ≠ 0 ↔ I a b)
    (hp : ∃ p, 0 < Y p) (hn : ∃ p, Y p < 0) :
    ¬ IsPreconnected {p : V × V | I p.1 p.2} := by
  obtain ⟨⟨a, b⟩, hab⟩ := hp
  obtain ⟨⟨c, d⟩, hcd⟩ := hn
  intro hs
  exact not_le_of_gt hcd (positive_along hs hc.continuousOn
    (fun p h => (hnz p.1 p.2).mpr h)
    (a := (a, b)) (b := (c, d))
    ((hnz _ _).mp hab.ne') ((hnz _ _).mp hcd.ne) hab).le

/-- Join (a,b) to (c,d) via (a,t) and (c,t). The slices of the relation
are subsets of V, and their images in V × V meet at these two pairs. -/
theorem preconnected_of_transverse
    (row : ∀ a, (∃ b, I a b) → IsPreconnected {b | I a b})
    (col : ∀ b, (∃ a, I a b) → IsPreconnected {a | I a b})
    (bridge : ∀ a b c d, I a b → I c d → ∃ t, I a t ∧ I c t) :
    IsPreconnected {p : V × V | I p.1 p.2} := by
  apply isPreconnected_of_forall_pair
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  obtain ⟨t, hat, hct⟩ := bridge a b c d hab hcd
  let R := fun x : V => (fun y => (x, y)) '' {y | I x y}
  let C := (fun x => (x, t)) '' {x | I x t}
  have hR : ∀ x, I x t → IsPreconnected (R x) :=
    fun x hx => (row x ⟨t, hx⟩).image _ (continuous_const.prodMk continuous_id).continuousOn
  have hC : IsPreconnected C :=
    (col t ⟨a, hat⟩).image _ (continuous_id.prodMk continuous_const).continuousOn
  have subR : ∀ x, R x ⊆ {p : V × V | I p.1 p.2} := by
    rintro x _ ⟨y, hy, rfl⟩
    exact hy
  have subC : C ⊆ {p : V × V | I p.1 p.2} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  refine ⟨(R a ∪ C) ∪ R c, union_subset (union_subset (subR a) subC) (subR c),
    Or.inl (Or.inl ⟨b, hab, rfl⟩), Or.inr ⟨d, hcd, rfl⟩, ?_⟩
  exact IsPreconnected.union (c, t) (Or.inr ⟨c, hct, rfl⟩) ⟨t, hct, rfl⟩
    (IsPreconnected.union (a, t) ⟨t, hat, rfl⟩ ⟨a, hat, rfl⟩ (hR a hat) hC) (hR c hct)

/-- Preconnected slices with a common transverse vector exclude a continuous
two-sided reading whose nonzero set is exactly the independent pairs. -/
theorem transverse_obstruction
    (row : ∀ a, (∃ b, I a b) → IsPreconnected {b | I a b})
    (col : ∀ b, (∃ a, I a b) → IsPreconnected {a | I a b})
    (bridge : ∀ a b c d, I a b → I c d → ∃ t, I a t ∧ I c t)
    (hc : Continuous Y) (hnz : ∀ a b, Y (a, b) ≠ 0 ↔ I a b)
    (hp : ∃ p, 0 < Y p) (hn : ∃ p, Y p < 0) : False :=
  independent_pairs_not_preconnected hc hnz hp hn (preconnected_of_transverse row col bridge)

end Pairs

section Determinant

variable {X : Type*} [TopologicalSpace X] {Y D : X → ℝ}

/-- The squared reading leaves two pointwise choices, coincident at zero. -/
theorem pointwise_orientation {y d : ℝ} (hsq : y ^ 2 = 4 * d ^ 2) :
    y = 2 * d ∨ y = -(2 * d) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hsq]
  ring

/-- Both choices give the same vanishing locus. -/
theorem reading_ne_zero_iff {y d : ℝ} (hsq : y ^ 2 = 4 * d ^ 2) :
    y ≠ 0 ↔ d ≠ 0 := by
  rcases pointwise_orientation hsq with h | h <;> simp [h]

/-- Agreement at one positive determinant, together with an attained
negative reading, fixes the reading on the whole domain. -/
theorem orientation_from_positive
    (hc : Continuous Y) (hsq : ∀ p, Y p ^ 2 = 4 * D p ^ 2)
    (pos : IsPreconnected {p | 0 < D p}) (neg : IsPreconnected {p | D p < 0})
    {a : X} (ha : 0 < Y a) (hda : 0 < D a)
    (hn : ∃ p, Y p < 0) : ∀ p, Y p = 2 * D p := by
  have hpos : ∀ p, 0 < D p → 0 < Y p := by
    intro p hp
    exact positive_along pos hc.continuousOn
      (fun x h => (reading_ne_zero_iff (hsq x)).mpr (ne_of_gt h))
      (a := a) (b := p) hda hp ha
  obtain ⟨b, hb⟩ := hn
  have hdb : D b < 0 := by
    rcases lt_or_gt_of_ne ((reading_ne_zero_iff (hsq b)).mp hb.ne) with h | h
    · exact h
    · exact (not_lt_of_ge (hpos b h).le hb).elim
  intro p
  rcases pointwise_orientation (hsq p) with h | h
  · exact h
  rcases lt_trichotomy (D p) 0 with hd | hd | hd
  · have hpb := positive_along neg hc.continuousOn
      (fun x hx => (reading_ne_zero_iff (hsq x)).mpr (ne_of_lt hx))
      (a := p) (b := b) hd hdb (by linarith)
    exact (not_lt_of_ge hpb.le hb).elim
  · linarith
  · linarith [hpos p hd]

/-- For two preconnected determinant regions the orientation choice is global.
Both signs of the reading must occur, since the absolute value also solves
the pointwise square identity. -/
theorem global_orientation
    (hc : Continuous Y) (hsq : ∀ p, Y p ^ 2 = 4 * D p ^ 2)
    (pos : IsPreconnected {p | 0 < D p}) (neg : IsPreconnected {p | D p < 0})
    (hp : ∃ p, 0 < Y p) (hn : ∃ p, Y p < 0) :
    (∀ p, Y p = 2 * D p) ∨ (∀ p, Y p = -(2 * D p)) := by
  obtain ⟨a, ha⟩ := hp
  rcases lt_or_gt_of_ne ((reading_ne_zero_iff (hsq a)).mp ha.ne') with hd | hd
  · right
    have hsq' : ∀ p, Y p ^ 2 = 4 * (-D p) ^ 2 := by simpa using hsq
    have pos' : IsPreconnected {p | 0 < -D p} := by simpa using neg
    have neg' : IsPreconnected {p | -D p < 0} := by simpa using pos
    simpa using orientation_from_positive (D := fun p => -D p)
      hc hsq' pos' neg' ha (neg_pos.mpr hd) hn
  · exact Or.inl (orientation_from_positive hc hsq pos neg ha hd hn)

end Determinant

end R2D204.Orientation
