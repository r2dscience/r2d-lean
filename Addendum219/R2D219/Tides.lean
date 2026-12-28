/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 219 — What Does the Magic Angle Count?
-/
import Std

/-!
# Three different conditions in the lunar comparison

Work in common integer units after clearing denominators. Let β = b/d
and let j/L be the common lunar phase ratio of the outward pair.
F and M are the magnitudes of the inward semimajor-axis rates for Mf
and Mm. N and Q are the outward rates for N₂ and Q₁. The same positive
conversion factor relates both inward magnitudes to their powers.

The signed eccentricity rule and the angular factors are inputs from
the physical model. The proofs concern their algebraic consequences.
-/

namespace R2D219.Tides

/-- Inward eccentricity response after omitting the common positive factor
and multiplying by d. The two phase ratios are 1 and 0. -/
def inward (b d F M : Int) : Int :=
  (d - b) * F - b * M

/-- Total signed response in units with the common denominator dL cleared. -/
def combined (b d j L F M N Q : Int) : Int :=
  L * inward b d F M + ((L * b - j * d) * N + (L * b - j * d) * Q)

theorem inward_identity (b d F M : Int) :
    inward b d F M = d * F - b * (F + M) := by
  unfold inward
  rw [Int.sub_mul, Int.mul_add]
  omega

/-- For d and F + M positive, this is F / (F + M) = β. -/
theorem inward_zero_iff (b d F M : Int) :
    inward b d F M = 0 ↔ d * F = b * (F + M) := by
  rw [inward_identity, Int.sub_eq_zero]

/-- Matching inward and outward scale rates removes β from the response. -/
theorem matched_identity (b d j L F M N Q : Int) (h : N + Q = F + M) :
    combined b d j L F M N Q = d * (L * F - j * (F + M)) := by
  unfold combined
  rw [← Int.mul_add, h, inward_identity, Int.mul_sub, Int.sub_mul,
      Int.mul_sub, Int.mul_assoc L b, Int.mul_assoc j d,
      Int.mul_left_comm L d, Int.mul_left_comm j d]
  omega

/-- With nonzero denominators, the matched comparison requires the
fortnightly share to be j/L. -/
theorem matched_zero_iff (b d j L F M N Q : Int) (hd : 0 < d)
    (h : N + Q = F + M) :
    combined b d j L F M N Q = 0 ↔ L * F = j * (F + M) := by
  rw [matched_identity b d j L F M N Q h, Int.mul_eq_zero, Int.sub_eq_zero]
  omega

theorem two_thirds_identity (b d F M N Q : Int) (h : N + Q = F + M) :
    combined b d 2 3 F M N Q = d * (F - 2 * M) := by
  rw [matched_identity b d 2 3 F M N Q h]
  exact congrArg (d * ·) (by omega)

theorem two_thirds_zero_iff (b d F M N Q : Int) (hd : 0 < d)
    (h : N + Q = F + M) :
    combined b d 2 3 F M N Q = 0 ↔ F = 2 * M := by
  rw [matched_zero_iff b d 2 3 F M N Q hd h]
  omega

/-- A common positive calibration preserves the ratio condition. -/
theorem common_scale_iff (g L j F M : Int) (hg : 0 < g) :
    L * (g * F) = j * (g * F + g * M) ↔ L * F = j * (F + M) := by
  rw [← Int.mul_add, Int.mul_left_comm L g, Int.mul_left_comm j g]
  exact ⟨Int.eq_of_mul_eq_mul_left (by omega), congrArg (g * ·)⟩

/-- Set u/v = sin² ε. A and B absorb the other factors and a common
positive scale. The two squared angular amplitudes enter separately. -/
def fortnightly (A u : Int) : Int := A * (u * u)

def monthly (B u v : Int) : Int := B * ((2 * v - 3 * u) * (2 * v - 3 * u))

theorem angular_identity (u v : Int) :
    2 * v - 3 * u = 3 * (v - u) - v := by
  omega

theorem monthly_zero_iff (B u v : Int) (hB : 0 < B) :
    monthly B u v = 0 ↔ 3 * u = 2 * v := by
  unfold monthly
  rw [Int.mul_eq_zero, Int.mul_eq_zero]
  omega

theorem magic_fortnightly_positive (A u v : Int) (hA : 0 < A)
    (hv : 0 < v) (hm : 3 * u = 2 * v) :
    0 < fortnightly A u := by
  have hu : 0 < u := by omega
  exact Int.mul_pos hA (Int.mul_pos hu hu)

/-- An active fortnightly term and zero monthly term imply a positive
inward response at β < 1. -/
theorem magic_inward_positive (b d A B u v : Int) (hb : b < d)
    (hA : 0 < A) (hB : 0 < B) (hv : 0 < v) (hm : 3 * u = 2 * v) :
    0 < inward b d (fortnightly A u) (monthly B u v) := by
  unfold inward
  rw [(monthly_zero_iff B u v hB).mpr hm, Int.mul_zero, Int.sub_zero]
  exact Int.mul_pos (by omega) (magic_fortnightly_positive A u v hA hv hm)

/-- At the angular zero the matched response is dF in the cleared units,
so the magic angle cannot balance the N₂ and Q₁ comparison. -/
theorem magic_matched_positive (b d A B u v N Q : Int) (hd : 0 < d)
    (hA : 0 < A) (hB : 0 < B) (hv : 0 < v) (hm : 3 * u = 2 * v)
    (h : N + Q = fortnightly A u + monthly B u v) :
    0 < combined b d 2 3 (fortnightly A u) (monthly B u v) N Q := by
  rw [two_thirds_identity b d _ _ N Q h, (monthly_zero_iff B u v hB).mpr hm,
      Int.mul_zero, Int.sub_zero]
  exact Int.mul_pos hd (magic_fortnightly_positive A u v hA hv hm)

end R2D219.Tides
