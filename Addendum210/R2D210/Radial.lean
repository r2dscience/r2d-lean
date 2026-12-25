import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The two radial turns

Use y = p/R, x = m/p, k = p²/L², A = (ε²−1)k and B = xk.
The numerator W is the product NH.  The angle ratio D is dφ/dχ.
The input first integral and the physical meanings of these quantities
are stated in the manuscript. All angular rates use the positive orientation.
-/

namespace R2D210.Radial
noncomputable section
set_option autoImplicit false

def F (x A B y : ℝ) : ℝ := A + 2*B*y - y^2 + 2*x*y^3

def gap (e y : ℝ) : ℝ := e^2 - (y-1)^2

def rem (x y : ℝ) : ℝ := 1 - (4+2*y)*x

variable {x e y A B W D : ℝ}

theorem semilatus (p a Rp Ra : ℝ) (hp : Rp*(1+e) = p)
    (ha : Ra*(1-e) = p) (hm : 2*a = Rp+Ra) : p = a*(1-e^2) := by
  linear_combination -(1-e)/2 * hp - (1+e)/2 * ha - (1-e^2)/2 * hm

/-- Normalization N²( dt/dτ )² − H²( dR/ds )² − (L/R)² = 1,
with k (dR/ds)² = (dy/dφ)² and k (L/R)² = y². -/
theorem normalization (N H E T v z k Y : ℝ)
    (hn : N^2*T^2 - H^2*v^2 - z^2 = 1) (he : E = N^2*T)
    (hv : k*v^2 = Y^2) (hz : k*z^2 = y^2) :
    (N*H)^2*Y^2 = k*E^2 - N^2*(k+y^2) := by
  rw [he]
  linear_combination -k*N^2 * hn - (N*H)^2 * hv - N^2 * hz

theorem clock (k E x y : ℝ) :
    k*E^2 - (1-2*x*y)*(k+y^2) = F x ((E^2-1)*k) (x*k) y := by
  unfold F
  ring

theorem derivative (x A B y : ℝ) :
    HasDerivAt (F x A B) (2*(B-y+3*x*y^2)) y := by
  have d := hasDerivAt_id' y
  unfold F
  exact (((((d.const_mul (2*B)).const_add A).sub (d.pow 2)).add
    ((d.pow 3).const_mul (2*x))).congr_deriv (by norm_num; ring))

/-- Differentiating the first integral away from a turn gives the cubic
contribution to the inverse-radius equation under W = 1. -/
theorem acceleration (x A B : ℝ) {u v : ℝ → ℝ} {t a : ℝ}
    (du : HasDerivAt u (v t) t) (dv : HasDerivAt v a t)
    (h : ∀ s, (v s)^2 = F x A B (u s)) (hn : v t ≠ 0) :
    a + u t = B + 3*x*(u t)^2 := by
  have hF := (derivative x A B (u t)).comp t du
  have hv := dv.pow 2
  rw [show (fun s => (v s)^2) = F x A B ∘ u from funext h] at hv
  have h' := hv.unique hF
  norm_num at h'
  apply mul_right_cancel₀ hn
  linear_combination h'/2

theorem endpoint_coefficient (he : e ≠ 0) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) : B = 1-(3+e^2)*x := by
  unfold F at hp ha
  apply mul_left_cancel₀ he
  linear_combination (hp-ha)/4

/-- Interpolate the residual at the two turns after removing the quadratic gap. -/
theorem factorization (he : e ≠ 0) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) (y : ℝ) :
    F x A B y = gap e y * rem x y := by
  unfold F at hp ha ⊢
  unfold gap rem
  apply mul_left_cancel₀ he
  linear_combination (e+y-1)/2 * hp + (e-y+1)/2 * ha

theorem gap_factors (e y : ℝ) : gap e y = (1+e-y)*(y-(1-e)) := by
  unfold gap
  ring

theorem gap_positive (hl : 1-e < y) (hr : y < 1+e) : 0 < gap e y := by
  rw [gap_factors]
  exact mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)

theorem anomaly (e c s : ℝ) (h : c^2+s^2=1) :
    gap e (1+e*c) = (-e*s)^2 := by
  unfold gap
  linear_combination -e^2 * h

theorem rem_at (x q : ℝ) : rem x (1+q) = 1-(6+2*q)*x := by
  unfold rem
  ring

theorem positive_iff (hx : 0 ≤ x) :
    (∀ y : ℝ, y ≤ 1+e → 0 < rem x y) ↔ (6+2*e)*x < 1 := by
  constructor
  · intro h
    have hp := h (1+e) le_rfl
    rw [rem_at] at hp
    linarith
  · intro h y hy
    unfold rem
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) hx]

theorem ratio {C G : ℝ} (hg : 0 < G) (hc : 0 < C) (hw : 0 < W) (hd : 0 < D)
    (h : D^2 * (G*C) = W^2 * G) : D = W / Real.sqrt C := by
  apply (eq_div_iff (Real.sqrt_pos_of_pos hc).ne').mpr
  apply (sq_eq_sq₀ (by positivity) hw.le).mp
  rw [mul_pow,Real.sq_sqrt hc.le]
  apply mul_right_cancel₀ hg.ne'
  linear_combination h

/-- Cancel only on the open arc. No division by the endpoint gap is used
at either turn. -/
theorem return_ratio (he : 0 < e) (hp : F x A B (1+e) = 0)
    (ha : F x A B (1-e) = 0) (hx : 0 ≤ x) (hb : (6+2*e)*x < 1)
    (hl : 1-e < y) (hr : y < 1+e) (hw : 0 < W) (hd : 0 < D)
    (h : D^2 * F x A B y = W^2 * gap e y) :
    D = W / Real.sqrt (rem x y) := by
  rw [factorization he.ne' hp ha] at h
  exact ratio (gap_positive hl hr) ((positive_iff hx).mpr hb y hr.le) hw hd h

theorem reciprocal_slope (q : ℝ) :
    HasDerivAt (fun x => 1 / Real.sqrt (rem x (1+q))) (3+q) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (4+2*(1+q))).const_sub 1
  have s := h.sqrt (by norm_num)
  exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).div s (by norm_num)).congr_deriv
    (by norm_num; ring)

/-- Any first-order departure of NH from unity is transmitted without
attenuation to the local slope of the angular ratio. -/
theorem general_slope (q : ℝ) {w : ℝ → ℝ} {s : ℝ}
    (h0 : w 0 = 1) (hd : HasDerivAt w s 0) :
    HasDerivAt (fun x => w x / Real.sqrt (rem x (1+q))) (3+q+s) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (4+2*(1+q))).const_sub 1
  have r := h.sqrt (by norm_num)
  exact (hd.div r (by norm_num)).congr_deriv (by norm_num [h0]; ring)

/-- For H = 1 the first-order term has no radial modulation. -/
theorem flat_slope (q : ℝ) :
    HasDerivAt (fun x => Real.sqrt (1-2*x*(1+q)) / Real.sqrt (rem x (1+q))) 2 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (1+q)).const_sub 1
  have r := h.sqrt (by norm_num)
  exact (general_slope q (by norm_num) r).congr_deriv (by norm_num; ring)

/-- The reciprocal clock contributes a strictly positive increment over
the flat radial comparison throughout an exterior arc with xy > 0. -/
theorem increment (hxy : 0 < x*y) (hl : 0 < 1-2*x*y) (hr : 0 < rem x y) :
    0 < 1 / Real.sqrt (rem x y) - Real.sqrt (1-2*x*y) / Real.sqrt (rem x y) := by
  have h : Real.sqrt (1-2*x*y) < 1 := by
    nlinarith [Real.sq_sqrt hl.le]
  rw [← sub_div]
  exact div_pos (sub_pos.mpr h) (Real.sqrt_pos_of_pos hr)

end
end R2D210.Radial
