/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 242 · Occupation bounds and two independent readings

Hold the local tally L and the other available readings fixed. The
normalized energy or energy difference is y = N m. Here N is the
directed count and m is the positive occupation or its positive change.
We specify exactly which values m can take in each comparison.
-/

namespace R2D.A242.Selection

/-- The reduced occupation pair gives the first common reading, positive when K is positive. -/
theorem first_overlap {N K : Nat} (hN : 0 < N) :
    N * (K / Nat.gcd N K) = Nat.lcm N K ∧
    K * (N / Nat.gcd N K) = Nat.lcm N K := by
  have hg := Nat.gcd_pos_of_pos_left K hN
  constructor
  · apply Nat.mul_left_cancel hg
    rw [Nat.gcd_mul_lcm, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right N K)]
  · apply Nat.mul_left_cancel hg
    rw [Nat.gcd_mul_lcm, Nat.mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left N K),
      Nat.mul_comm K N]

/-- Every common reading uses the reduced occupations multiplied by
one and the same integer. The factor zero gives the common vacuum. -/
theorem overlap_iff {N K m n : Nat} (hN : 0 < N) (hK : 0 < K) :
    N * m = K * n ↔
      ∃ t, m = (K / Nat.gcd N K) * t ∧ n = (N / Nat.gcd N K) * t := by
  obtain ⟨a,b⟩ := first_overlap (K := K) hN
  constructor
  · intro eq
    obtain ⟨t, ht⟩ := Nat.lcm_dvd (m := N) (n := K) (k := N*m) ⟨m,rfl⟩ ⟨n,eq⟩
    refine ⟨t, Nat.mul_left_cancel hN ?_, Nat.mul_left_cancel hK ?_⟩
    · rw [← Nat.mul_assoc, a, ← ht]
    · rw [← Nat.mul_assoc, b, ← ht, eq]
  · rintro ⟨t,rfl,rfl⟩
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, a, b]

/-- All positive occupations through B are admissible at each count. -/
def OverlapThrough (N K B : Nat) : Prop :=
  ∃ m n, 0 < m ∧ m ≤ B ∧ 0 < n ∧ n ≤ B ∧ N*m = K*n

/-- The exact cap at which two readings can first agree. -/
def threshold (N K : Nat) : Nat :=
  max (K / Nat.gcd N K) (N / Nat.gcd N K)

theorem overlap_through_iff {N K B : Nat} (hN : 0 < N) (hK : 0 < K) :
    OverlapThrough N K B ↔ threshold N K ≤ B := by
  unfold threshold
  constructor
  · rintro ⟨m,n,hm,mb,hn,nb,eq⟩
    obtain ⟨t,a,b⟩ := (overlap_iff hN hK).mp eq
    exact Nat.max_le_of_le_of_le (Nat.le_trans (Nat.le_of_dvd hm ⟨t,a⟩) mb)
      (Nat.le_trans (Nat.le_of_dvd hn ⟨t,b⟩) nb)
  · intro cap
    obtain ⟨a,b⟩ := first_overlap (K := K) hN
    exact ⟨_,_, Nat.div_gcd_pos_of_pos_right N hK, Nat.le_trans (Nat.le_max_left _ _) cap,
      Nat.div_gcd_pos_of_pos_left K hN, Nat.le_trans (Nat.le_max_right _ _) cap, a.trans b.symm⟩

/-- At N = 1, K = 2 a cap of one separates the counts and two permits
the ambiguity in the two schedules of Addendum 241. -/
theorem cap_one_and_two :
    ¬OverlapThrough 1 2 1 ∧ OverlapThrough 1 2 2 := by
  rw [overlap_through_iff (by decide) (by decide), overlap_through_iff (by decide) (by decide)]
  decide

/-- Two positive readings of a fixed count. The two multipliers may
be chosen independently and are not observed. -/
def Fits (N x y : Nat) : Prop :=
  ∃ a b, 0 < a ∧ 0 < b ∧ x = N*a ∧ y = N*b

theorem fits_iff_dvd {N x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    Fits N x y ↔ N ∣ Nat.gcd x y := by
  rw [Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨a,b,_,_,e,f⟩
    exact ⟨⟨a,e⟩,⟨b,f⟩⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨a,b,Nat.pos_of_mul_pos_left hx,Nat.pos_of_mul_pos_left hy,rfl,rfl⟩

/-- Exactly one positive count fits the two readings with coprime
multipliers. Coprimality is an extra condition on the admitted tests. -/
theorem primitive_pair_iff {N x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    (∃ a b, 0 < a ∧ 0 < b ∧ x = N*a ∧ y = N*b ∧ Nat.gcd a b = 1) ↔
      N = Nat.gcd x y := by
  constructor
  · rintro ⟨a,b,_,_,rfl,rfl,h⟩
    rw [Nat.gcd_mul_left,h,Nat.mul_one]
  · rintro rfl
    exact ⟨_,_,Nat.div_gcd_pos_of_pos_left y hx,Nat.div_gcd_pos_of_pos_right x hy,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm,
      Nat.gcd_div_gcd_div_gcd_of_pos_left hx⟩

/-- With unrestricted positive multipliers and no other constraints,
the two readings single out a unique count exactly when their gcd is one. -/
theorem unique_iff {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    (∀ N K, Fits N x y → Fits K x y → N = K) ↔ Nat.gcd x y = 1 := by
  constructor
  · intro unique
    exact unique _ _ ((fits_iff_dvd hx hy).mpr (Nat.dvd_refl _))
      ((fits_iff_dvd hx hy).mpr (Nat.one_dvd _))
  · intro h N K hN hK
    rw [fits_iff_dvd hx hy,h] at hN hK
    exact (Nat.eq_one_of_dvd_one hN).trans (Nat.eq_one_of_dvd_one hK).symm

end R2D.A242.Selection
