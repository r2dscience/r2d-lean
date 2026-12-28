/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Comparison

/-!
On the full lattice, all strict criteria are available. A signed
change is spacelike precisely when two strict reference tests
reverse its order. All witnesses are constructed in integers.
-/
namespace R2D.Order
open Directional Comparison

def back (p : Change) : Change := ⟨-p.t, (Comparison.flip p).v⟩
def proj (p : Change) := dot p.v p.v
def trial (p : Change) (k j : Int) : Change :=
  ⟨k * proj p, ⟨-(j*p.v.x),-(j*p.v.y),-(j*p.v.z)⟩⟩
def ChangesOrder (p : Change) := ∃ a b : Change,
    Strict a ∧ Strict b ∧ 0 < pair p a ∧ pair p b < 0

theorem pair_back (p q : Change) : pair (back p) q = -pair p q := by
  simp only [pair,back,Comparison.flip,dot,Int.neg_mul]
  omega

theorem form_back (p : Change) : form (back p) = form p := by
  simp only [form,back,Comparison.flip,area,dot,sq,Int.neg_mul_neg]

theorem strict_forward {p : Change} (h : Strict p) : Forward p :=
  ⟨Int.le_of_lt h.1,Int.le_of_lt h.2⟩

theorem strict_pair {p q : Change} (hp : Forward p) (ht : 0 < p.t) (hq : Strict q) :
    0 < pair p q := by
  have u : dot p.v p.v ≤ sq p.t := by
    have h := hp.2
    unfold form area at h
    omega
  have v : dot q.v q.v < sq q.t := by
    have h := hq.2
    unfold form area at h
    omega
  have d := Int.lt_of_le_of_lt (Int.le_trans (cauchy p.v q.v)
    (Int.mul_le_mul_of_nonneg_right u (norm_nonneg _)))
    (Int.mul_lt_mul_of_pos_left v (show 0 < sq p.t from Int.mul_pos ht ht))
  have g := future_pair hp (strict_forward hq)
  rw [← square_product] at d
  by_cases e : pair p q = 0
  · unfold pair at e
    rw [show dot p.v q.v = -(p.t*q.t) by omega] at d
    simp only [sq,Int.neg_mul_neg] at d
    omega
  · omega

theorem norm_trial (p : Change) (k j : Int) :
    dot (trial p k j).v (trial p k j).v = sq j * proj p := by
  simp only [dot,trial,proj,sq,Int.neg_mul_neg,Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem trial_form (p : Change) (k j : Int) :
    form (trial p k j) = proj p * (sq k * proj p - sq j) := by
  rw [form,area,norm_trial]
  change sq (k*proj p)-sq j*proj p = _
  rw [square_product,Int.mul_sub,Int.mul_comm (sq j) (proj p)]
  simp only [sq,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem pair_trial (p : Change) (k j : Int) :
    pair p (trial p k j) = proj p * (k*p.t-j) := by
  simp only [pair,trial,proj,dot,Int.mul_neg,Int.mul_sub,Int.add_mul,Int.mul_add]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem proj_pos {p : Change} (h : form p < 0) : 0 < proj p := by
  unfold form area at h
  have := square_nonneg p.t
  unfold proj
  omega

theorem strict_trial {p : Change} {k j : Int} (h : form p < 0) (hk : 0 < k)
    (ok : sq j < sq k * proj p) : Strict (trial p k j) := by
  have positive := proj_pos h
  refine ⟨Int.mul_pos hk positive, ?_⟩
  rw [trial_form]
  exact Int.mul_pos positive (show 0 < sq k * proj p - sq j by omega)

theorem tie {p : Change} (h : form p < 0) :
    Strict (trial p 1 p.t) ∧ pair p (trial p 1 p.t)=0 := by
  constructor
  · apply strict_trial h (by decide)
    simp only [sq,Int.one_mul,proj]
    unfold form area sq at h
    omega
  · rw [pair_trial,Int.one_mul,Int.sub_self,Int.mul_zero]

theorem perturb (t k : Int) :
    sq k * (sq t + 1) - sq (k*t+1) = k*(k-2*t)-1 := by
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have mul : t*(k*2)=2*(t*k) := by ac_rfl
  omega

theorem slack {p : Change} (h : form p < 0) {k : Int} (hk : 2 ≤ k)
    (ht : 2*p.t+2 ≤ k) : sq (k*p.t+1) < sq k * proj p := by
  have g := perturb p.t k
  have b := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k-2*p.t by omega)
    (show 0 ≤ k by omega)
  have z : sq p.t+1 ≤ proj p := by
    unfold form area at h
    unfold proj
    omega
  have d := Int.mul_le_mul_of_nonneg_left z (square_nonneg k)
  omega

theorem negative_test {p : Change} (h : form p < 0) :
    ∃ q, Strict q ∧ pair p q < 0 := by
  let k := max 2 (2*p.t+2)
  have hk : 2 ≤ k := by unfold k; omega
  have ht : 2*p.t+2 ≤ k := by unfold k; omega
  refine ⟨_,strict_trial h (by omega) (slack h hk ht),?_⟩
  rw [pair_trial,show k*p.t-(k*p.t+1) = -1 by omega,Int.mul_neg,Int.mul_one]
  have := proj_pos h
  omega

theorem sign_change (p : Change) : ChangesOrder p ↔ form p < 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,u,v⟩
    apply Classical.byContradiction
    intro h
    by_cases e : 0 ≤ p.t
    · have k := future_pair (p:=p) ⟨e,by omega⟩ (strict_forward hb)
      omega
    · have k := future_pair (p:=back p) ⟨by simp [back]; omega,by rw [form_back]; omega⟩
        (strict_forward ha)
      rw [pair_back] at k
      omega
  · intro h
    obtain ⟨a,ha,u⟩ := negative_test (p:=back p) (by rw [form_back];exact h)
    obtain ⟨b,hb,v⟩ := negative_test h
    rw [pair_back] at u
    exact ⟨a,b,ha,hb,by omega,v⟩

theorem all_tests (p : Change) : Forward p ↔ ∀ q, Strict q → 0 ≤ pair p q := by
  constructor
  · exact fun h _ g => future_pair h (strict_forward g)
  · intro h
    have a := h anchor (by simp [Strict,anchor,origin,form,area,sq,dot])
    rw [anchor_pair] at a
    refine ⟨a,?_⟩
    apply Classical.byContradiction
    intro neg
    obtain ⟨b,hb,e⟩ := negative_test (p:=p) (by omega)
    have := h b hb
    omega

theorem equal_if_all_tie {p : Change} (h : ∀ q, Strict q → pair p q = 0) :
    p.t=0 ∧ p.v=origin := by
  have a := h anchor (by simp [Strict,anchor,origin,form,area,sq,dot])
  rw [anchor_pair] at a
  exact ⟨a,(pure_exchange _ a).mp ((all_tests p).mpr (fun q u => by rw [h q u]; omega))⟩

end R2D.Order
