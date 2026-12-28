/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Directional
import FourCell

/-!
Which family of signed changes can share a reciprocal agreement test?
The comparison only asks for orientation, opposition and pairwise
nonnegative cross agreement. Maximality is relative to a domain D,
which may be finite. Time units and physical realizability are separate.
-/
namespace R2D.Comparison
open Directional

structure Change where
  t : Int
  v : Triple
  deriving Repr, DecidableEq

abbrev Family := Change → Prop

def encode (a b c d : Int) : Change :=
  ⟨FourCell.N a b c d, ⟨FourCell.x a b c d, FourCell.y a b c d, FourCell.z' a b c d⟩⟩
def flip (p : Change) : Change := ⟨p.t, ⟨-p.v.x,-p.v.y,-p.v.z⟩⟩
def pair (p q : Change) := p.t*q.t + dot p.v q.v
def form (p : Change) := area p.t p.v
def anchor : Change := ⟨1,origin⟩
def Forward (p : Change) := 0 ≤ p.t ∧ 0 ≤ form p
def Strict (p : Change) := 0 < p.t ∧ 0 < form p
def Allowed (D : Family) : Family := fun p => D p ∧ Forward p
def Inside (K D : Family) := ∀ p, K p → D p
def Opposed (K : Family) := ∀ p, K p → K (flip p)
structure Compatible (D K : Family) : Prop where
  domain : Inside K D
  oriented : ∀ p, K p → 0 ≤ pair p anchor
  opposed : Opposed K
  together : ∀ p q, K p → K q → 0 ≤ pair p q

def Maximal (D K : Family) := Compatible D K ∧
    ∀ L : Family, Compatible D L → Inside K L → Inside L K

theorem decode_scaled (p : Change) :
    encode (p.t+p.v.x+p.v.y+p.v.z) (p.t+p.v.x-p.v.y-p.v.z)
      (p.t-p.v.x+p.v.y-p.v.z) (p.t-p.v.x-p.v.y+p.v.z) =
       ⟨4*p.t,⟨4*p.v.x,4*p.v.y,4*p.v.z⟩⟩ := by
  simp only [encode, FourCell.N, FourCell.x, FourCell.y, FourCell.z',
    Change.mk.injEq, Triple.mk.injEq]
  omega

theorem cross_agreement (a b c d e f g h : Int) :
    pair (encode a b c d) (encode e f g h) = 4*(a*e+b*f+c*g+d*h) := by
  simp only [encode,pair,dot,FourCell.N,FourCell.x,FourCell.y,FourCell.z',
    Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

theorem count_form (a b c d : Int) :
    form (encode a b c d) = 2*(FourCell.U a b c d - FourCell.A a b c d) := by
  rw [← FourCell.signed_pairs]
  simp only [form,encode,area,dot,sq,FourCell.Q,FourCell.square]
  omega

theorem flip_twice (p : Change) : flip (flip p) = p := by simp [flip]

theorem form_flip (p : Change) : form (flip p) = form p := by
  simp only [flip,form,area,dot,Int.neg_mul_neg]

theorem anchor_pair (p : Change) : pair p anchor = p.t := by
  simp [anchor,origin,pair,dot]

theorem opposed_pair (p : Change) : pair p (flip p) = form p := by
  simp only [pair,form,flip,area,dot,sq,Int.mul_neg]
  omega

theorem pair_symm (p q : Change) : pair p q = pair q p := by
  simp only [pair,dot,Int.mul_comm]

theorem square_product (x y : Int) : sq (x*y) = sq x * sq y := by
  unfold sq
  ac_rfl

theorem cauchy (v w : Triple) : sq (dot v w) ≤ dot v v * dot w w := by
  have h := lagrange v w
  have t := norm_nonneg (cross v w)
  change 0 ≤ sq (v.y*w.z - v.z*w.y) + sq (v.z*w.x - v.x*w.z) + sq (v.x*w.y - v.y*w.x) at t
  omega

theorem nonneg_of_square {a b : Int} (h : sq b ≤ sq a) (u : 0 ≤ a) : 0 ≤ a+b := by
  apply Classical.byContradiction
  intro neg
  have gt : a < -b := by omega
  have k := Int.mul_lt_mul_of_pos_left gt (show 0 < -b by omega)
  have l := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt gt) u
  simp only [Int.neg_mul_neg] at k
  unfold sq at h
  omega

theorem future_pair {p q : Change} (hp : Forward p) (hq : Forward q) :
    0 ≤ pair p q := by
  have u : dot p.v p.v ≤ sq p.t := by
    have h := hp.2
    unfold form area at h
    omega
  have v : dot q.v q.v ≤ sq q.t := by
    have h := hq.2
    unfold form area at h
    omega
  apply nonneg_of_square _ (Int.mul_nonneg hp.1 hq.1)
  rw [square_product]
  exact Int.le_trans (cauchy p.v q.v) (Int.le_trans
    (Int.mul_le_mul_of_nonneg_right u (norm_nonneg _))
    (Int.mul_le_mul_of_nonneg_left v (square_nonneg _)))

theorem necessary {D K : Family} (ok : Compatible D K) : Inside K (Allowed D) := by
  intro p hp
  refine ⟨ok.domain p hp, ?_, ?_⟩
  · rw [← anchor_pair]
    exact ok.oriented p hp
  · rw [← opposed_pair]
    exact ok.together p _ hp (ok.opposed p hp)

theorem sufficient {D : Family} (op : Opposed D) : Compatible D (Allowed D) := by
  refine ⟨fun _ h => h.1,?_,?_,fun _ _ h k => future_pair h.2 k.2⟩
  · intro p h
    rw [anchor_pair]
    exact h.2.1
  · intro p h
    refine ⟨op p h.1,h.2.1,?_⟩
    rw [form_flip]
    exact h.2.2

theorem greatest {D : Family} (op : Opposed D) : Maximal D (Allowed D) :=
  ⟨sufficient op, fun _ h _ => necessary h⟩

theorem unique {D K : Family} (op : Opposed D) :
    Maximal D K ↔ K = Allowed D := by
  constructor
  · intro h
    have small := necessary h.1
    have large := h.2 _ (sufficient op) small
    exact funext fun p => propext ⟨small p,large p⟩
  · rintro rfl
    exact greatest op

theorem test_at_one {D : Family} (op : Opposed D) (p : Change) :
    (∃ K : Family, Compatible D K ∧ K p) ↔ Allowed D p := by
  constructor
  · rintro ⟨_,ok,h⟩
    exact necessary ok p h
  · exact fun h => ⟨_,sufficient op,h⟩

theorem directions (p : Change) : Forward p ↔
    0 ≤ p.t ∧ ∀ n, n ≠ origin → 0 ≤ product p.t p.v n := by
  rw [←all_nonnegative]
  unfold Forward form area
  omega

theorem pure_exchange (p : Change) (h : p.t=0) :
    Forward p ↔ p.v = origin := by
  rw [← norm_zero]
  have := norm_nonneg p.v
  simp only [Forward,form,area,h,sq,Int.mul_zero]
  omega

theorem first_test :
    form (encode 6 2 2 0)=24 ∧ Strict (encode 6 2 2 0) ∧
    form (encode 7 1 1 1)= -8 ∧ ¬ Forward (encode 7 1 1 1) := by
  simp [form,Strict,Forward,encode,FourCell.N,FourCell.x,FourCell.y,FourCell.z',area,sq,dot]

end R2D.Comparison
