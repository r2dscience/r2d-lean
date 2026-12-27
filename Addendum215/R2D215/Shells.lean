import Std

/-!
# Two orbits at two common shells

The application supplies squared factors S_p(R)^2 = 1 - 4m/p - 2m/R.
Order the two rows by increasing p and the columns by increasing R.
After one common positive denominator has been cleared, write the rows
as (A, B) and (C, D). The two additive shifts are b = B - A and c = C - A.

These proofs concern finite natural-number comparisons. The orbital
formula, the presence of two common shells, and the conversion to
cleared counts are hypotheses of the application.
-/

namespace R2D215.Shells

/-- The cross-product excess is exactly the product of the two shifts. -/
theorem cross_excess (a b c : Nat) :
    (a + b) * (a + c) = a * (a + b + c) + b * c := by
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

/-- Zero additive mixed difference with both shifts positive gives
    a strict multiplicative inequality. -/
theorem cross_strict {A B C D : Nat}
    (mix : A + D = B + C) (col : A < B) (row : A < C) :
    A * D < B * C := by
  have hb : 0 < B - A := by omega
  have hc : 0 < C - A := by omega
  have eq := cross_excess A (B - A) (C - A)
  have hd : A + (B - A) + (C - A) = D := by omega
  rw [hd, Nat.add_sub_of_le (Nat.le_of_lt col),
    Nat.add_sub_of_le (Nat.le_of_lt row)] at eq
  rw [eq]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hb hc)

/-- Independent row and column factors would force equal cross-products. -/
theorem no_rank_one {A B C D : Nat}
    (mix : A + D = B + C) (col : A < B) (row : A < C) :
    ¬ ∃ u v r s : Nat, A = u * r ∧ B = u * s ∧ C = v * r ∧ D = v * s := by
  rintro ⟨u, v, r, s, ha, hb, hc, hd⟩
  apply Nat.ne_of_lt (cross_strict mix col row)
  rw [ha, hb, hc, hd]
  ac_rfl

/-- Positive row multipliers cannot make the rows agree at both shells.
    In fact positivity of the first multiplier alone suffices. -/
theorem no_common_row_scaling {A B C D : Nat}
    (mix : A + D = B + C) (col : A < B) (row : A < C)
    {u v : Nat} (hu : 0 < u) :
    ¬ (u * A = v * C ∧ u * B = v * D) := by
  rintro ⟨left, right⟩
  apply Nat.ne_of_lt (cross_strict mix col row)
  apply Nat.mul_left_cancel hu
  calc
    u * (A * D) = (u * A) * D := (Nat.mul_assoc _ _ _).symm
    _ = (v * C) * D := by rw [left]
    _ = (v * D) * C := by ac_rfl
    _ = (u * B) * C := by rw [right]
    _ = u * (B * C) := Nat.mul_assoc _ _ _

end R2D215.Shells
