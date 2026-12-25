import R2D210.Profile

/-! # Distinct radial calibrations with exactly the same return angle
Fix one size parameter x. Vary eccentricity over the whole family at
that x. The profile is used only on the sampled band 0 ≤ t ≤ 2x.
-/
namespace R2D210.Blind
open Real R2D210.Orbit R2D210.Profile
noncomputable section
set_option autoImplicit false

def alt (x a s : ℝ) :=
  let r := s/x - 1
  1 + a*x*(r-r^3)*√(1-4*x-2*s)

def drift (e u : ℝ) := q e u - (q e u)^3

variable {x e a : ℝ}

theorem normalized (x a : ℝ) : alt x a 0 = 1 := by norm_num [alt]

theorem rewrite (hx : 0 < x) (a r : ℝ) :
    alt x a (x*(1+r)) = 1+a*x*(r-r^3)*√(1-(6+2*r)*x) := by
  unfold alt
  dsimp only
  rw [mul_div_cancel_left₀ _ hx.ne',add_sub_cancel_left,
    show 1-4*x-2*(x*(1+r))=1-(6+2*r)*x by ring]

theorem band (hx : 0 < x) (ha : |a| ≤ 1)
    {r : ℝ} (hr : |r| ≤ 1) :
    1-x ≤ alt x a (x*(1+r)) ∧ alt x a (x*(1+r)) ≤ 1+x := by
  have hr2 : r^2 ≤ 1 := by nlinarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  have h1 : |r-r^3| ≤ 1 := by
    rw [show r-r^3 = r*(1-r^2) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr2)]
    nlinarith [mul_nonneg (abs_nonneg r) (sq_nonneg r)]
  have h2 : |√(1-(6+2*r)*x)| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_iff]
    have u := mul_nonneg (show 0 ≤ 6+2*r by linarith [(abs_le.mp hr).1]) hx.le
    constructor <;> linarith
  have z : |a*x*(r-r^3)*√(1-(6+2*r)*x)| ≤ x := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hx]
    have h0 := mul_le_mul_of_nonneg_right ha hx.le
    have h3 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    exact (mul_le_mul h3 h2 (abs_nonneg _) (by positivity)).trans (by linarith)
  rw [rewrite hx]
  obtain ⟨h,k⟩ := abs_le.mp z
  constructor <;> linarith

theorem distinct (hx : 0 < x) (hu : x ≤ 1/16) (ha : a ≠ 0) :
    alt x a (x*(1+1/2)) ≠ 1 := by
  rw [rewrite hx]
  have hp : 0 < 1-(6+2*(1/2))*x := by linarith
  have h0 : (1/2:ℝ)-(1/2:ℝ)^3 ≠ 0 := by norm_num
  exact fun h => mul_ne_zero (mul_ne_zero (mul_ne_zero ha hx.ne') h0)
    (sqrt_pos_of_pos hp).ne' (by linarith)

theorem zero_mean (e : ℝ) : avg (drift e) = 0 := by
  unfold drift
  rw [Orbit.sub (cq e) ((cq e).pow 3), (moments e).1]
  simp only [q,mul_pow]
  rw [Orbit.mul]
  simp [avg, integral_cos_pow_three, sin_two_pi]

theorem equal_advance (hx : 0 < x) (hu : x ≤ 1/16) (he : |e| ≤ 1) (a : ℝ) :
    turn (alt x a) x e = advance x e := by
  have h : (fun u => alt x a (t x e u)/√(1-v x e u)-1) =
      (fun u => base x e u + a*x*drift e u) := by
    funext u
    unfold t
    rw [rewrite hx]
    change (1+a*x*drift e u * √(1-v x e u))/√(1-v x e u)-1 =
      1/√(1-v x e u)-1+a*x*drift e u
    rw [add_div, mul_div_cancel_right₀ _ (pos he hx.le hu u).ne']
    ring
  have hc : Continuous (drift e) := (cq e).sub ((cq e).pow 3)
  rw [turn,h,Orbit.add (cb he hx.le hu) (continuous_const.mul hc),Orbit.mul,zero_mean,
    mul_zero, add_zero]
  rfl

end
end R2D210.Blind
