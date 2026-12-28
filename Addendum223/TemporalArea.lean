/-
R²D • Temporal comparison of complementary count records
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The integers T₂, X₂ are doubled coordinates. A common positive reference
ratio a/b acts on paired counts by a/b in one direction and b/a in the
other. The equations are cleared of denominators. Nonnegative roots
represent durations only when calibrated as such. Integer statements
about roots therefore apply to pairs admitting them, or to rational
examples after one common rescaling.
-/
namespace R2D.TemporalArea

def time2 (p q : Int) := p + q
def space2 (p q : Int) := p - q
def area (p q : Int) := p*q

def Change (a b p q u v : Int) : Prop :=
  0 < a ∧ 0 < b ∧ u*b=p*a ∧ v*a=q*b

def Equivalent (p q u v : Int) : Prop := ∃ a b, Change a b p q u v

theorem recover (p q : Int) :
    time2 p q + space2 p q = 2*p ∧ time2 p q - space2 p q = 2*q := by
  unfold time2 space2
  omega

theorem factor_four (p q : Int) :
    time2 p q * time2 p q - space2 p q * space2 p q = 4*area p q := by
  simp only [time2,space2,area,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm q p]
  omega

theorem invariant {a b p q u v : Int} (h : Change a b p q u v) :
    area u v = area p q := by
  obtain ⟨ha,hb,hp,hq⟩ := h
  apply Int.eq_of_mul_eq_mul_left (show a*b ≠ 0 by have := Int.mul_pos ha hb; omega)
  calc
    _ = (u*b)*(v*a) := by unfold area; ac_rfl
    _ = (p*a)*(q*b) := by rw [hp,hq]
    _ = _ := by unfold area; ac_rfl

/-- The first positive count fixes a comparison of the reference units. -/
theorem complete {p q u v : Int} (hp : 0 < p) (hu : 0 < u) :
    Equivalent p q u v ↔ area u v = area p q := by
  constructor
  · rintro ⟨_,_,h⟩
    exact invariant h
  · intro h
    exact ⟨u,p,hu,hp,Int.mul_comm _ _,(Int.mul_comm v u).trans
      (h.trans (Int.mul_comm p q))⟩

theorem same_interval {a b p q u v : Int} (h : Change a b p q u v) :
    time2 u v * time2 u v - space2 u v * space2 u v =
    time2 p q * time2 p q - space2 p q * space2 p q := by
  rw [factor_four,factor_four,invariant h]

theorem common_reference {a b p q u v r s w x : Int}
    (h : Change a b p q u v) (k : Change a b r s w x) :
    Change a b (p+r) (q+s) (u+w) (v+x) := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · rw [Int.add_mul,Int.add_mul,h.2.2.1,k.2.2.1]
  · rw [Int.add_mul,Int.add_mul,h.2.2.2,k.2.2.2]

theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have t : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg t t

theorem minimum (p q : Int) :
    4*area p q ≤ time2 p q * time2 p q := by
  have e := factor_four p q
  have h := square_nonnegative (space2 p q)
  omega

theorem minimum_iff (p q : Int) :
    4*area p q = time2 p q * time2 p q ↔ p=q := by
  have h := factor_four p q
  constructor
  · intro e
    apply Classical.byContradiction
    intro hn
    have ne : space2 p q ≠ 0 := by unfold space2; omega
    have := Int.mul_ne_zero ne ne
    omega
  · rintro rfl
    simp only [space2,Int.sub_self,Int.zero_mul,Int.sub_zero] at h
    exact h.symm

def Root (p q d : Int) : Prop := 0 ≤ d ∧ d*d=area p q

theorem root_preserved {a b p q u v d : Int} (h : Change a b p q u v) :
    Root u v d ↔ Root p q d := by
  unfold Root
  rw [invariant h]

theorem cross_obstruction (p q r s : Int) :
    (p*s + r*q)*(p*s + r*q) - 4*(area p q * area r s) =
    (p*s - r*q)*(p*s - r*q) := by
  have e := factor_four (p*s) (r*q)
  have f : area (p*s) (r*q) = area p q * area r s := by unfold area; ac_rfl
  rw [f] at e
  unfold time2 space2 at e
  omega

def gap (p q r s d e : Int) := area (p+r) (q+s) - (d+e)*(d+e)

theorem gap_expand {p q r s d e : Int} (h : Root p q d) (k : Root r s e) :
    gap p q r s d e = (p*s+r*q)-2*(d*e) := by
  simp only [gap, area, Int.mul_add,Int.add_mul,Int.mul_comm e d]
  have h' := h.2
  have k' := k.2
  unfold area at h' k'
  omega

theorem gap_factor {p q r s d e : Int} (h : Root p q d) (k : Root r s e) :
    gap p q r s d e * (p*s+r*q + 2*(d*e)) = (p*s-r*q)*(p*s-r*q) := by
  have e1 : (d*e)*(d*e) = area p q * area r s := by
    rw [← h.2,← k.2]
    ac_rfl
  have e2 : (2*(d*e))*(2*(d*e)) = 4*(area p q * area r s) := by
    rw [← e1, show (4:Int)=2*2 by decide]
    ac_rfl
  rw [gap_expand h k,← cross_obstruction,← e2]
  generalize p*s+r*q = a
  generalize 2*(d*e) = b
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm b a]
  omega

theorem positive_factor {p q r s d e : Int} (h : Root p q d) (k : Root r s e)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    0 < p*s+r*q + 2*(d*e) := by
  have := Int.mul_nonneg h.1 k.1
  have := Int.mul_pos hp hs
  have := Int.mul_pos hr hq
  omega

theorem pooling_bound {p q r s d e : Int} (h : Root p q d) (k : Root r s e)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    (d+e)*(d+e) ≤ area (p+r) (q+s) := by
  have f := positive_factor h k hp hq hr hs
  apply Int.le_of_mul_le_mul_right _ f
  have g := gap_factor h k
  unfold gap at g
  rw [Int.sub_mul] at g
  have := square_nonnegative (p*s-r*q)
  omega

theorem pooling_equality {p q r s d e : Int} (h : Root p q d) (k : Root r s e)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    (d+e)*(d+e) = area (p+r) (q+s) ↔ p*s=r*q := by
  have g := gap_factor h k
  constructor
  · intro he
    have hz : gap p q r s d e = 0 := by unfold gap; omega
    rw [hz,Int.zero_mul] at g
    apply Classical.byContradiction
    intro hn
    have ne : p*s-r*q ≠ 0 := by omega
    exact Int.mul_ne_zero ne ne g.symm
  · intro he
    have f := positive_factor h k hp hq hr hs
    have hz : p*s-r*q = 0 := by omega
    rw [hz,Int.zero_mul] at g
    have hg : gap p q r s d e = 0 := by
      apply Classical.byContradiction
      intro hn
      exact Int.mul_ne_zero hn (by omega) g
    unfold gap at hg
    omega

/-- Even the same two margin lists admit different sums of roots. -/
theorem two_pairings :
    Root 4 1 2 ∧ Root 1 4 2 ∧ Root 4 4 4 ∧ Root 1 1 1 ∧
    area (4+1) (1+4) = 25 ∧ (2:Int)+2 < 4+1 := by unfold Root; decide

theorem same_times :
    Root 8 2 4 ∧ Root 2 8 4 ∧ Root 5 5 5 ∧
    time2 8 2 = time2 5 5 ∧ time2 2 8 = time2 5 5 ∧
    (8:Int)+2 = 5+5 ∧ (4:Int)+4 < 5+5 := by unfold Root; decide

def Additive (F : Int → Int → Int) : Prop :=
  ∀ p q r s, 0 < p → 0 < q → 0 < r → 0 < s →
    F (p+r) (q+s) = F p q + F r s

def DoubleInvariant (F : Int → Int → Int) : Prop :=
  ∀ p q, 0 < p → 0 < q → F (2*p) q = F p (2*q)

/-- Even one reversible change of reference suffices to rule out a
nonzero additive function of the two pooled counts only. -/
theorem endpoint_obstruction (F : Int → Int → Int) (h : Additive F)
    (k : DoubleInvariant F) (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    F p q = 0 := by
  have e2 := h p q p q hp hq hp hq
  have e4 := h (2*p) (2*q) (2*p) (2*q) (by omega) (by omega) (by omega) (by omega)
  have e5 := h (4*p) (4*q) p q (by omega) (by omega) hp hq
  have mix := h (4*p) q p (4*q) (by omega) hq hp (by omega)
  have a := k (2*p) q (by omega) hq
  have b := k p (2*q) hp (by omega)
  rw [show p+p=2*p by omega,show q+q=2*q by omega] at e2
  rw [show 2*p+2*p=4*p by omega,show 2*q+2*q=4*q by omega] at e4
  rw [show 4*p+p=5*p by omega,show 4*q+q=5*q by omega] at e5
  rw [show 4*p+p=5*p by omega,show q+4*q=5*q by omega] at mix
  rw [show 2*(2*p)=4*p by omega] at a
  rw [show 2*(2*q)=4*q by omega] at b
  omega

end R2D.TemporalArea
