import R2D195.Multiplicity

/-!
# Least multiplicity and recursive comparison

The number of admissible extensions depends on both transitions.
Divisibility composes, while minimal sizes can decrease upon comparing
the endpoints directly.
-/
namespace R2D195

/-- Drop orientation when testing a size. -/
theorem unsigned_iff (k l : ℤ) (r : ℕ) (hr : 0 < r) :
    Carries k l r ↔ k.natAbs ∣ r * l.natAbs := by
  rw [carries_iff k l r hr, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]

/-- Cancel the common part of two unsigned windings. -/
theorem cancel_windings (a b r : ℕ) (ha : 0 < a) :
    a ∣ r*b ↔ a / Nat.gcd a b ∣ r := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hc : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have he : (a/g * g ∣ r * (b/g) * g) ↔ a ∣ r*b := by
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  rw [← he, Nat.mul_dvd_mul_iff_right hg]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- For k nonzero this is the denominator of l/k in lowest terms. -/
def leastSize (k l : ℤ) : ℕ := k.natAbs / Nat.gcd k.natAbs l.natAbs

theorem size_positive {k : ℤ} (l : ℤ) (hk : k ≠ 0) : 0 < leastSize k l := by
  have h := Int.natAbs_pos.mpr hk
  exact Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h)

theorem size_iff {k : ℤ} (l : ℤ) (r : ℕ) (hk : k ≠ 0) (hr : 0 < r) :
    Carries k l r ↔ leastSize k l ∣ r :=
  (unsigned_iff k l r hr).trans (cancel_windings _ _ _ (Int.natAbs_pos.mpr hk))

theorem minimum_size {k : ℤ} (l : ℤ) (hk : k ≠ 0) :
    IsLeast {r : ℕ | 0 < r ∧ Carries k l r} (leastSize k l) := by
  have h := size_positive l hk
  refine ⟨⟨h, (size_iff l _ hk h).mpr (dvd_refl _)⟩, ?_⟩
  intro r hr
  exact Nat.le_of_dvd hr.1 ((size_iff l r hk hr.1).mp hr.2)

theorem unmarked_iff (l : ℤ) (r : ℕ) (hr : 0 < r) :
    Carries 0 l r ↔ l = 0 := by
  have hr' : (r:ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [carries_iff 0 l r hr, zero_dvd_iff, mul_eq_zero]
  exact or_iff_right hr'

/-- This is a theorem about admissible cardinalities. It does not assert
that arbitrary assignments have a globally ordered choice of branches. -/
theorem compose_sizes {k l j : ℤ} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (first : Carries k l r) (second : Carries l j s) : Carries k j (r*s) := by
  rw [carries_iff _ _ _ (Nat.mul_pos hr hs), Nat.cast_mul, mul_assoc]
  exact dvd_trans ((carries_iff _ _ _ hr).mp first)
    (mul_dvd_mul_left _ ((carries_iff _ _ _ hs).mp second))

theorem direct_divides {k l : ℤ} (j : ℤ) (hk : k ≠ 0) (hl : l ≠ 0) :
    leastSize k j ∣ leastSize k l * leastSize l j := by
  have hr := size_positive l hk
  have hs := size_positive j hl
  exact (size_iff j _ hk (Nat.mul_pos hr hs)).mp
    (compose_sizes hr hs (minimum_size l hk).1.2 (minimum_size j hl).1.2)

theorem round_trip : leastSize 2 2 = 1 ∧ leastSize 2 1 * leastSize 1 2 = 2 := by decide

/-- Two coprime collection sizes determine divisibility relative to the target. -/
theorem coprime_target (k l : ℤ) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hc : Nat.Coprime r s) :
    (Carries k l r ∧ Carries k l s) ↔ k ∣ l := by
  rw [unsigned_iff _ _ _ hr, unsigned_iff _ _ _ hs, ← Int.natAbs_dvd_natAbs]
  constructor
  · intro h
    have hd := Nat.dvd_gcd h.1 h.2
    rwa [Nat.gcd_mul_right, hc.gcd_eq_one, one_mul] at hd
  · intro h
    exact ⟨dvd_mul_of_dvd_right h _, dvd_mul_of_dvd_right h _⟩

end R2D195
