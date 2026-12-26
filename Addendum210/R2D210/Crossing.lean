import R2D210.Signal

/-! # The swept angle before the next perihelion

The reference is the direction at radial phase zero. Angles are lifted
to the real line. The profile parameter is called a in this module.
-/
namespace R2D210.Crossing
open Real R2D210.Orbit R2D210.Profile R2D210.Blind R2D210.Signal
noncomputable section
set_option autoImplicit false

def rate (x e a u : ℝ) := alt x a (t x e u) / √(1-v x e u)
def angle (x e a r : ℝ) := ∫ u in (0:ℝ)..r, rate x e a u
def radius (p e u : ℝ) := p / (1 + q e u)

variable {x e p : ℝ}

theorem harmonic (hp : 0 < p) (he : 0 < e) (hu : e < 1) :
    2*(p/(1+e))*(p/(1-e))/(p/(1+e)+p/(1-e)) = p := by
  have hm : 0 < 1-e := by linarith
  have hs : 0 < p/(1+e)+p/(1-e) := by positivity
  rw [div_eq_iff hs.ne']
  field_simp
  ring

theorem radius_iff (hp : 0 < p) (he : 0 < e) (hu : e < 1) (u : ℝ) :
    radius p e u = p ↔ cos u = 0 := by
  have hd : 0 < 1+q e u := by
    unfold q
    nlinarith [(abs_le.mp (abs_cos_le_one u)).1]
  rw [radius, div_eq_iff hd.ne', q]
  constructor
  · intro h
    have h' : p * (e * cos u) = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hp.ne')).resolve_left he.ne'
  · intro h
    simp [h]

theorem direction (p e u : ℝ) (h : cos u = 0) :
    HasDerivAt (radius p e) (p*e*sin u) u := by
  have hc : HasDerivAt (fun v => 1 + e*cos v) (e * -sin u) u :=
    ((hasDerivAt_cos u).const_mul e).const_add 1
  have hd := (hasDerivAt_const u p).div hc (by simp [h])
  simpa [radius, q, h, mul_assoc] using hd

theorem two_passages (p e : ℝ) :
    HasDerivAt (radius p e) (p*e) (π/2) ∧ HasDerivAt (radius p e) (-(p*e)) (3*π/2) := by
  constructor
  · simpa [sin_pi_div_two] using direction p e (π/2) cos_pi_div_two
  · rw [show 3*π/2 = π/2+π by ring]
    simpa [sin_add_pi, sin_pi_div_two] using
      direction p e (π/2+π) (by rw [cos_add_pi, cos_pi_div_two, neg_zero])

theorem rate_split (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a u : ℝ) :
    rate x e a u = 1/√(1-v x e u)+a*x*drift e u := by
  unfold rate t
  rw [Blind.rewrite hx]
  change (1+a*x*drift e u*√(1-v x e u))/√(1-v x e u) = _
  rw [add_div, mul_div_cancel_right₀ _ (Orbit.pos he hx.le hu u).ne']

theorem at_shell (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a u : ℝ)
    (h : cos u = 0) : rate x e a u = rate x e 0 u := by
  simp [rate_split hx hu he, drift, q, h]

theorem integral_drift (e r : ℝ) :
    (∫ u in (0:ℝ)..r, drift e u) = wave e (sin r) := by
  unfold drift
  simp only [q, mul_pow]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (continuous_const.mul continuous_cos) _ _)
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_cos.pow 3)) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_cos_pow_three, sin_zero]
  unfold wave
  ring

theorem swept (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a r : ℝ) :
    angle x e a r = angle x e 0 r + a * (x*wave e (sin r)) := by
  have hc : Continuous (drift e) := (cq e).sub ((cq e).pow 3)
  have hd : Continuous (fun u => 1/√(1-v x e u)) :=
    (continuous_const (y:=(1:ℝ))).div
      (continuous_sqrt.comp ((continuous_const (y:=(1:ℝ))).sub (cv x e)))
      (fun u => (Orbit.pos he hx.le hu u).ne')
  simp only [angle, rate_split hx hu he, zero_mul, add_zero]
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    integral_drift, mul_assoc]

theorem difference (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a b r : ℝ) :
    angle x e a r - angle x e b r = (a-b)*(x*wave e (sin r)) := by
  rw [swept hx hu he a, swept hx hu he b]
  ring

theorem apses (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a : ℝ) :
    angle x e a π = angle x e 0 π ∧ angle x e a (2*π) = angle x e 0 (2*π) := by
  rw [swept hx hu he a, swept hx hu he a (2*π)]
  simp [sin_pi, sin_two_pi, origin]

theorem outward (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a : ℝ) :
    angle x e a (π/2) = angle x e 0 (π/2) + a * gain x e := by
  rw [swept hx hu he a, sin_pi_div_two, at_one]

theorem inward (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a : ℝ) :
    angle x e a (3*π/2) = angle x e 0 (3*π/2) - a * gain x e := by
  have h : sin (3*π/2) = -1 := by
    rw [show 3*π/2 = π/2+π by ring, sin_add_pi, sin_pi_div_two]
  rw [swept hx hu he a, h, Signal.odd, mul_neg, at_one, mul_neg, sub_eq_add_neg]

theorem recover (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1) (a : ℝ) :
    (angle x e a (π/2) - angle x e 0 (π/2))/gain x e = a := by
  have h : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  rw [outward hx hu h a, add_sub_cancel_left, mul_div_cancel_right₀ _ (Signal.positive hx he hv).ne']

theorem separation (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1) (a b u : ℝ) :
    |angle x e a u - angle x e b u| ≤ |a-b| * gain x e := by
  have h : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  rw [difference hx hu h, abs_mul]
  exact mul_le_mul_of_nonneg_left (Signal.bound hx he hv u) (abs_nonneg _)

theorem greatest_iff (hx : 0 < x) (hu : x ≤ 1/16) (he : 0 < e) (hv : e < 1)
    (hp : 0 < p) {a b : ℝ} (hab : a ≠ b) (u : ℝ) :
    |angle x e a u - angle x e b u| = |a-b| * gain x e ↔ radius p e u = p := by
  have h : |e| ≤ 1 := by rw [abs_of_pos he]; exact hv.le
  rw [difference hx hu h, abs_mul, mul_right_inj' (abs_ne_zero.mpr (sub_ne_zero.mpr hab)),
    peak_iff hx he hv, radius_iff hp he hv]

end
end R2D210.Crossing
