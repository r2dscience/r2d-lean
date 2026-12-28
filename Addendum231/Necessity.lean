/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D231

/-- (L,v) is a successful admissible reading. Everything required for
continuation is included before taking the maximum. -/
structure Family (H u : Nat) where
  ok : Nat → Nat → Prop
  valid : ∀ {L v}, ok L v → 0 < L ∧ 0 < v ∧ H*u=L*v

variable {H u : Nat} (F : Family H u)

theorem strict_iff {L v : Nat} (a : F.ok L v) (h : 0 < u) :
    u < v ↔ L < H := by
  obtain ⟨p,_,e⟩ := F.valid a
  rw [← Nat.mul_lt_mul_left p, ← e, Nat.mul_lt_mul_right h]

theorem unit_iff {L v : Nat} (a : F.ok L v) (h : 0 < u) :
    u = v ↔ L = H := by
  obtain ⟨p,_,e⟩ := F.valid a
  constructor
  · intro t
    rw [← t] at e
    exact Nat.mul_right_cancel h e.symm
  · intro t
    rw [← t] at e
    exact Nat.mul_left_cancel p e

theorem antitone {L K v w : Nat} (a : F.ok L v) (b : F.ok K w) :
    L ≤ K ↔ w ≤ v := by
  obtain ⟨p,_,e⟩ := F.valid a
  obtain ⟨_,q,f⟩ := F.valid b
  rw [← Nat.mul_le_mul_right_iff q, ← f, e,Nat.mul_le_mul_left_iff p]

theorem maximum_bounded {P : Nat → Prop} (m : Nat) (e : ∃ i ≤ m, P i) :
    ∃ j ≤ m, P j ∧ ∀ i ≤ m, P i → i ≤ j := by
  induction m with
  | zero =>
    obtain ⟨i,h,g⟩ := e
    exact ⟨i,h,g,fun _ _ _ => by omega⟩
  | succ m ih =>
    by_cases h : P (m+1)
    · exact ⟨_, Nat.le_refl _,h,fun _ z _ => z⟩
    have low : ∀ i ≤ m+1, P i → i ≤ m := by
      intro i li g
      have nn : i ≠ m+1 := fun eq => h (eq ▸ g)
      omega
    obtain ⟨i,l,g⟩ := e
    obtain ⟨j,u',v',w⟩ := ih ⟨i,low i l g,g⟩
    exact ⟨j,by omega,v',fun t a b => w t (low t a b) b⟩

theorem capacity {L v D : Nat} (a : F.ok L v) (d : D ≤ L) :
    D*v ≤ H*u := by
  rw [(F.valid a).2.2]
  exact Nat.mul_le_mul_right v d

def Optimal (L v : Nat) : Prop :=
  F.ok L v ∧ ∀ K w, F.ok K w → K ≤ L ∧ v ≤ w

theorem attained (some : ∃ L v, F.ok L v) : ∃ L v, Optimal F L v := by
  have b : ∀ L v, F.ok L v → L ≤ H*u := by
    intro L v a
    obtain ⟨_,p,e⟩ := F.valid a
    rw [e]
    exact Nat.le_mul_of_pos_right _ p
  obtain ⟨L,v,a⟩ := some
  obtain ⟨j,_,⟨w,c⟩,d⟩ := maximum_bounded (P := fun k => ∃ v, F.ok k v)
    (H*u) ⟨L,b L v a,v,a⟩
  refine ⟨j,w,c,?_⟩
  intro K z s
  have t := d K (b K z s) ⟨z,s⟩
  exact ⟨t,(antitone F s c).mp t⟩

theorem necessity {L v : Nat} (opt : Optimal F L v) (p : 0 < u) :
    (∀ K w, F.ok K w → u < w) ↔ L < H := by
  constructor
  · intro h
    exact (strict_iff F opt.1 p).mp (h L v opt.1)
  · intro h K w a
    exact (strict_iff F a p).mpr (Nat.lt_of_le_of_lt (opt.2 K w a).1 h)

theorem strict_run_bound (v : Nat → Nat) (M D : Nat) (p : 0 < D)
    (bound : ∀ i, D*v i ≤ M) (step : ∀ i, v i < v (i+1)) : False := by
  have grow : ∀ i, i ≤ v i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := step i; omega
  have up := Nat.le_trans (Nat.le_mul_of_pos_left (v (M+1)) p) (bound (M+1))
  have := grow (M+1)
  omega

end R2D231
