import Std

/-!
# Reading area from a pair of slopes

Take two rational slopes proportional by the same positive factor to
β − 1 and β − 2/3. Clear one common denominator, including a factor of
three if needed. Write β = u/v with v positive and represent the two
slopes by m = 3u − 3v and n = 3u − 2v. The ratio R = n/m requires m ≠ 0.

All equalities of fractions below are cross products in the integers.
The hypotheses relating the slopes to a measured response are external
to these results.
-/

namespace R2D218.Area

/-- Recover both scaled entries and their difference from the two readings. -/
theorem recover_scaled_area (u v m n : Int)
    (hm : m = 3*u - 3*v) (hn : n = 3*u - 2*v) :
    v = n-m ∧ 3*u = 3*n-2*m ∧ 3*(v-u) = -m := by
  omega

/-- At a fixed common scale the linear inversion is unique. -/
theorem unique_scaled_area (u v a b : Int)
    (hm : 3*u - 3*v = 3*a - 3*b) (hn : 3*u - 2*v = 3*a - 2*b) :
    u = a ∧ v = b := by
  omega

/-- The first slope vanishes at the circular endpoint. The second one
changes sign at β = 2/3. Here v is positive because 0 ≤ u ≤ v and v ≠ 0. -/
theorem slope_signs (u v m n : Int)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≠ 0)
    (hm : m = 3*u - 3*v) (hn : n = 3*u - 2*v) :
    m < n ∧ m ≤ 0 ∧ (m = 0 ↔ u = v) ∧ (0 < n ↔ 2*v < 3*u) := by
  omega

/-- Two exact forms of the residual for a proposed ratio p/q. -/
theorem ratio_residual (u v m n p q : Int)
    (hm : m = 3*u - 3*v) (hn : n = 3*u - 2*v) :
    n*q - m*p = 3*(q-p)*u - (2*q-3*p)*v ∧
    n*q - m*p = q*v - 3*(q-p)*(v-u) := by
  rw [hm, hn]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  rw [Int.mul_comm q u, Int.mul_comm p u, Int.mul_comm q v, Int.mul_comm p v]
  omega

/-- For 0 ≤ β < 1 and R = p/q, both denominators are positive.
The equations read β = (2q−3p)/(3(q−p)) and s₋ = q/(6(q−p)),
where s₋ = (v−u)/(2v). -/
theorem inverse_from_ratio (u v m n p q : Int)
    (hu : 0 ≤ u) (huv : u < v) (hq : 0 < q)
    (hm : m = 3*u - 3*v) (hn : n = 3*u - 2*v) (hr : n*q = m*p) :
    0 < v ∧ m < 0 ∧ p < q ∧
    3*(q-p)*u = (2*q-3*p)*v ∧ 6*(q-p)*(v-u) = q*(2*v) := by
  have hp : p < q := by
    have hlt := Int.mul_lt_mul_of_pos_right (show m < n by omega) hq
    apply Decidable.byContradiction
    intro h
    have hle := Int.mul_le_mul_of_nonpos_left (show m ≤ 0 by omega)
      (show q ≤ p by omega)
    omega
  obtain ⟨ha, hs⟩ := ratio_residual u v m n p q hm hn
  rw [Int.mul_assoc 6, Int.mul_left_comm q 2]
  rw [Int.mul_assoc 3 (q-p) (v-u)] at hs
  omega

/-- Any two positive-denominator realizations of the ratio give the
same fraction, even if the two common scales differ. -/
theorem unique_fraction (u v a b p q : Int) (hp : p < q)
    (h : 3*(q-p)*u = (2*q-3*p)*v)
    (k : 3*(q-p)*a = (2*q-3*p)*b) :
    u*b = a*v := by
  apply Int.eq_of_mul_eq_mul_left (show 3*(q-p) ≠ 0 by omega)
  rw [← Int.mul_assoc, h, ← Int.mul_assoc _ a, k]
  ac_rfl

/-- Exact range of ratios for nondegenerate, noncircular forms. The
constructed integer representative uses m = −3q and n = −3p. -/
theorem admissible_ratio_iff (p q : Int) (hq : 0 < q) :
    (∃ u v m n : Int, 0 < u ∧ u < v ∧ m = 3*u - 3*v ∧
        n = 3*u - 2*v ∧ n*q = m*p) ↔ 3*p < 2*q := by
  constructor
  · rintro ⟨u, v, m, n, hu, huv, hm, hn, hr⟩
    obtain ⟨hv, _, hp, he, _⟩ :=
      inverse_from_ratio u v m n p q (by omega) huv hq hm hn hr
    have hpos := Int.mul_pos (show 0 < 3*(q-p) by omega) hu
    rw [he] at hpos
    apply Decidable.byContradiction
    intro h
    have hle := Int.mul_le_mul_of_nonpos_left (show 2*q-3*p ≤ 0 by omega)
      (show 0 ≤ v by omega)
    rw [Int.mul_zero] at hle
    omega
  · intro h
    refine ⟨2*q-3*p, 3*(q-p), -3*q, -3*p, by omega, by omega, by omega, by omega, ?_⟩
    ac_rfl

/-- Using the illustrative exact ratio −220 gives 662/663 and 1/1326. -/
theorem rounded_ratio (u v m n : Int)
    (hm : m = 3*u - 3*v) (hn : n = 3*u - 2*v) (hr : n = -220*m) :
    663*u = 662*v ∧ 1326*(v-u) = 2*v := by
  omega

/-- For the printed slopes, check the ratio and both inferred fractions.
Here a/b is the candidate area fraction and c/d is the smaller share. -/
def TableCheck (mNum mDen nNum nDen p q a b c d : Int) : Prop :=
  0 < mDen ∧ 0 < nDen ∧ mNum ≠ 0 ∧ 0 < q ∧ p < q ∧ 0 < b ∧ 0 < d ∧
  nNum*mDen*q = mNum*nDen*p ∧
  3*(q-p)*a = (2*q-3*p)*b ∧ 6*(q-p)*c = q*d ∧ 2*b*c = (b-a)*d

/-- M₂ and N₂ in the quoted table, retaining the displayed decimals. -/
theorem semidiurnal :
    TableCheck (-111) 3130 1740 223 (-1815400) 8251 5462702 5470953 8251 10941906 := by
  unfold TableCheck
  decide

/-- O₁ and Q₁ in the quoted table, retaining the displayed decimals. -/
theorem diurnal :
    TableCheck (-176) 4980 2200 283 (-62250) 283 187316 187599 283 375198 := by
  unfold TableCheck
  decide

end R2D218.Area
