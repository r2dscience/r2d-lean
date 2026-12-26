import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The common clock at fixed turns, Theorem 212.3

Write j = J/p for the normalized angular momentum. The two turning
equations are the inputs from the calibrated spherical orbit. The
radial scale H does not occur in either equation.
-/

namespace R2D212.Turns
noncomputable section
set_option autoImplicit false

def B (x e : ℝ) : ℝ := 1 - (3 + e ^ 2) * x

def disc (x e : ℝ) : ℝ := (1 - 2 * x) ^ 2 - 4 * e ^ 2 * x ^ 2

def turn (x j y : ℝ) : ℝ := (1 - 2 * x * y) * (1 + j ^ 2 * y ^ 2)

theorem turn_difference (x e j : ℝ) :
    turn x j (1 + e) - turn x j (1 - e) = 4 * e * (B x e * j ^ 2 - x) := by
  unfold turn B
  ring

theorem turn_product (x e j : ℝ) :
    turn x j (1 + e) * B x e - disc x e =
      (1 - 2 * x * (1 + e)) * (1 + e) ^ 2 * (B x e * j ^ 2 - x) := by
  unfold turn B disc
  ring

variable {x e j E : ℝ}

theorem momentum_product (he : 0 < e) (hp : E ^ 2 = turn x j (1 + e))
    (ha : E ^ 2 = turn x j (1 - e)) :
    B x e * j ^ 2 = x := by
  have h := turn_difference x e j
  rw [← hp, ← ha, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity))

theorem turning_constants (hx : 0 < x) (he : 0 < e)
    (hp : E ^ 2 = turn x j (1 + e)) (ha : E ^ 2 = turn x j (1 - e)) :
    j ^ 2 = x / B x e ∧ E ^ 2 = disc x e / B x e := by
  have hj := momentum_product he hp ha
  have hb : B x e ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hj
    exact hx.ne hj
  constructor
  · exact (eq_div_iff hb).mpr ((mul_comm _ _).trans hj)
  · apply (eq_div_iff hb).mpr
    have h := turn_product x e j
    rw [← hp, hj, sub_self, mul_zero] at h
    exact sub_eq_zero.mp h

theorem normalized_ratio (hx : 0 < x) (he : 0 < e)
    (hp : E ^ 2 = turn x j (1 + e)) (ha : E ^ 2 = turn x j (1 - e)) :
    (E / j) ^ 2 = disc x e / x := by
  have hj := momentum_product he hp ha
  have h := turn_product x e j
  rw [← hp, hj, sub_self, mul_zero] at h
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hj
    exact hx.ne hj
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ hj0) hx.ne').mpr
  rw [← sub_eq_zero.mp h, mul_assoc, hj]

/-- Converting the normalized ratio to the clock unit in (212.7). -/
theorem clock_scale {p c μ : ℝ} (hp : 0 < p) (hc : 0 < c) (hm : 0 < μ)
    (hj : 0 < j) (hE : 0 < E) (he : 0 < e) (hx : x = μ / (c ^ 2 * p))
    (htp : E ^ 2 = turn x j (1 + e)) (hta : E ^ 2 = turn x j (1 - e)) :
    E * p / (c * j) = Real.sqrt (p ^ 3 / μ) * Real.sqrt (disc x e) := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have hr := normalized_ratio hx0 he htp hta
  have hd : 0 ≤ disc x e := by
    rw [← (eq_div_iff hx0.ne').mp hr]
    positivity
  have hs : (E * p / (c * j)) ^ 2 =
      (Real.sqrt (p ^ 3 / μ) * Real.sqrt (disc x e)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ p ^ 3 / μ), Real.sq_sqrt hd]
    calc
      _ = (p / c) ^ 2 * (E / j) ^ 2 := by field_simp; ring
      _ = _ := by rw [hr, hx]; field_simp; ring
  have h := congrArg Real.sqrt hs
  rwa [Real.sqrt_sq (by positivity : 0 ≤ E * p / (c * j)),
    Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (p ^ 3 / μ) * Real.sqrt (disc x e))] at h

/-- Eliminate the two rates per unit σ in favour of the common time per angle. -/
theorem conserved_rates {p c n R t φ : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hR : 0 < R) (hφ : 0 < φ) (hE : E = n * c * t) (hj : p * j = R ^ 2 * φ) :
    t / φ = E * R ^ 2 / (c * (p * j) * n) := by
  rw [hE, hj]
  field_simp
  ring

theorem time_per_angle {p c μ : ℝ} (hp : 0 < p) (hc : 0 < c) (hm : 0 < μ)
    (hj : 0 < j) (hE : 0 < E) (he : 0 < e) (hx : x = μ / (c ^ 2 * p))
    (htp : E ^ 2 = turn x j (1 + e)) (hta : E ^ 2 = turn x j (1 - e))
    (q : ℝ) :
    E * (p / (1 + q)) ^ 2 / (c * (p * j) * (1 - 2 * x * (1 + q))) =
      Real.sqrt (p ^ 3 / μ) * Real.sqrt (disc x e) /
        ((1 + q) ^ 2 * (1 - 2 * x * (1 + q))) := by
  rw [← clock_scale hp hc hm hj hE he hx htp hta]
  have hr : E * (p / (1 + q)) ^ 2 / (c * (p * j) * (1 - 2 * x * (1 + q))) =
      (E * p / (c * j)) / ((1 + q) ^ 2 * (1 - 2 * x * (1 + q))) := by
    simp only [div_eq_mul_inv, mul_inv, mul_pow, inv_pow]
    rw [show p ^ 2 = p * p by ring]
    calc
      _ = (E * p * (c⁻¹ * j⁻¹) * (((1 + q) ^ 2)⁻¹ * (1 - 2 * x * (1 + q))⁻¹)) *
          (p * p⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  exact hr

/-- Equation (212.8) at an occupied mark. Here t, φ and χ stand for the
rates of the three readings with respect to the common orbit parameter. -/
theorem time_per_mark {p c μ q t φ χ : ℝ} (hp : 0 < p) (hc : 0 < c) (hm : 0 < μ)
    (hj : 0 < j) (hE : 0 < E) (he : 0 < e) (hx : x = μ / (c ^ 2 * p))
    (htp : E ^ 2 = turn x j (1 + e)) (hta : E ^ 2 = turn x j (1 - e))
    (hy : 0 < 1 + q) (hn : 0 < 1 - 2 * x * (1 + q)) (hφ : 0 < φ) (hχ : χ ≠ 0)
    (hclock : E = (1 - 2 * x * (1 + q)) * c * t)
    (hang : p * j = (p / (1 + q)) ^ 2 * φ) :
    t / χ = (Real.sqrt (p ^ 3 / μ) * Real.sqrt (disc x e) /
        ((1 + q) ^ 2 * (1 - 2 * x * (1 + q)))) * (φ / χ) := by
  rw [← time_per_angle hp hc hm hj hE he hx htp hta,
    ← conserved_rates hn hc (div_pos hp hy) hφ hclock hang]
  field_simp

end
end R2D212.Turns
