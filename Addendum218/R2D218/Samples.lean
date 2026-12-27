import Std

/-!
# Four equal phase shares

The clock counts are h−d, h, h+d, h with 0 ≤ d < h. We represent the
effective fraction by a numerator and a positive denominator. The proofs
apply to this finite comparison before choosing an orbital calibration.
-/

namespace R2D218.Samples

def num (h d : Nat) : Nat := 2 * (h^2 - d^2)

def den (h d : Nat) : Nat := 2 * h^2 - d^2

/-- The product of the two opposite counts. -/
theorem opposite_product (h d : Nat) (hd : d < h) :
    (h-d)*(h+d) = h^2 - d^2 := by
  have hle := Nat.mul_le_mul_left d (Nat.le_of_lt hd)
  rw [Nat.pow_two, Nat.pow_two, Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm h d]
  omega

/-- The denominator is the central square plus the product of opposite counts. -/
theorem split_den (h d : Nat) (hd : d < h) :
    den h d = h^2 + (h^2-d^2) := by
  have hlt := Nat.pow_lt_pow_left hd (by decide : 2 ≠ 0)
  unfold den
  omega

/-- All four clock counts are positive and the fraction is well defined.
Equality with one is attained exactly at a uniform clock. -/
theorem valid_samples (h d : Nat) (hd : d < h) :
    0 < h-d ∧ 0 < h ∧ 0 < h+d ∧ 0 < num h d ∧ num h d ≤ den h d ∧
    (num h d = den h d ↔ d = 0) := by
  have hlt := Nat.pow_lt_pow_left hd (by decide : 2 ≠ 0)
  have hz : d^2 = 0 ↔ d = 0 := by
    rw [Nat.pow_two, Nat.mul_eq_zero]
    simp
  unfold num den
  omega

/-- Multiply the sum of four reciprocal counts by h(h−d)(h+d).
The two central terms give two copies of the product of opposite counts. -/
theorem cleared_reciprocals (h d : Nat) (hd : d < h) :
    h*(h+d) + 2*((h-d)*(h+d)) + h*(h-d) = 2 * den h d := by
  rw [opposite_product h d hd, split_den h d hd, Nat.mul_add, Nat.mul_sub h h d, Nat.pow_two h]
  have hle := Nat.mul_le_mul_left h (Nat.le_of_lt hd)
  omega

/-- For total clock count 4h and equal phase shares 1/4, the effective
fraction is 4(h−d)(h+d) divided by the cleared reciprocal sum. -/
theorem four_share_fraction (h d : Nat) (hd : d < h) :
    4*((h-d)*(h+d)) * den h d =
      num h d * (h*(h+d) + 2*((h-d)*(h+d)) + h*(h-d)) := by
  rw [cleared_reciprocals h d hd, opposite_product h d hd]
  unfold num
  rw [show (4 : Nat) = 2*2 by decide]
  ac_rfl

/-- Increasing the contrast at fixed h strictly decreases the fraction. -/
theorem strict_decrease (h d e : Nat) (hde : d < e) (he : e < h) :
    num h e * den h d < num h d * den h e := by
  have hd := Nat.lt_trans hde he
  have hd2 := Nat.pow_lt_pow_left hd (by decide : 2 ≠ 0)
  have hde2 := Nat.pow_lt_pow_left hde (by decide : 2 ≠ 0)
  have hgap := Nat.sub_lt_sub_left hd2 hde2
  have hpos : 0 < h^2 := by omega
  have hcross := Nat.mul_lt_mul_of_pos_right hgap hpos
  rw [split_den h d hd, split_den h e he]
  unfold num
  rw [Nat.mul_assoc, Nat.mul_assoc 2, Nat.mul_add, Nat.mul_add (h^2 - d^2),
    Nat.mul_comm (h^2 - e^2) (h^2 - d^2)]
  omega

/-- Replication by k multiplies numerator and denominator by k². -/
theorem replicate_counts (h d k : Nat) :
    num (k*h) (k*d) = k^2 * num h d ∧ den (k*h) (k*d) = k^2 * den h d := by
  unfold num den
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_sub, Nat.mul_left_comm 2 (k^2),
    Nat.mul_left_comm 2 (k^2), ← Nat.mul_sub]
  exact ⟨rfl, rfl⟩

/-- Positive replication preserves the fraction and admissibility. -/
theorem replication (h d k : Nat) (hd : d < h) (hk : 0 < k) :
    k*d < k*h ∧ num (k*h) (k*d) * den h d = num h d * den (k*h) (k*d) := by
  obtain ⟨hn, he⟩ := replicate_counts h d k
  refine ⟨Nat.mul_lt_mul_of_pos_left hd hk, ?_⟩
  rw [hn, he]
  ac_rfl

/-- The original clock, a replication, an increased contrast and a decreased contrast. -/
theorem four_readings :
    num 10 6 * 41 = 32 * den 10 6 ∧
    num 20 12 * 41 = 32 * den 20 12 ∧
    num 20 13 * 631 = 462 * den 20 13 ∧
    num 20 11 * 679 = 558 * den 20 11 := by
  decide

end R2D218.Samples
