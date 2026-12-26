import R2D210.Blind

/-! # The angular difference at a radial mark and its extremal value

After the scale and profile coefficients are removed, the integrated
difference is an odd, strictly increasing function of the sine of the
radial phase. Its magnitude is greatest exactly at the two crossings.
-/
namespace R2D210.Signal
open Real
noncomputable section
set_option autoImplicit false

def wave (e z : ℝ) := e*(1-e^2)*z + e^3/3*z^3
def gain (x e : ℝ) := x*e*(1-2*e^2/3)

theorem at_one (x e : ℝ) : x*wave e 1 = gain x e := by
  unfold wave gain
  ring

theorem odd (e z : ℝ) : wave e (-z) = -wave e z := by
  unfold wave
  ring

theorem circle (z : ℝ) : wave 0 z = 0 := by simp [wave]

theorem origin (e : ℝ) : wave e 0 = 0 := by simp [wave]

variable {x e : ℝ}

theorem mono (he : 0 < e) (hu : e < 1) : StrictMono (wave e) := by
  have h₁ : 0 < e*(1-e^2) := mul_pos he (by nlinarith)
  have h₃ : 0 < e^3/3 := by positivity
  intro a b hab
  have hp : a^3 < b^3 := (show Odd 3 by decide).strictMono_pow hab
  exact add_lt_add (mul_lt_mul_of_pos_left hab h₁) (mul_lt_mul_of_pos_left hp h₃)

theorem positive (hx : 0 < x) (he : 0 < e) (hu : e < 1) :
    0 < gain x e := by
  rw [← at_one]
  exact mul_pos hx (by simpa only [origin] using (mono he hu) zero_lt_one)

theorem zero_iff (hx : 0 < x) (he : 0 < e) (hu : e < 1) (u : ℝ) :
    x*wave e (sin u) = 0 ↔ sin u = 0 := by
  rw [mul_eq_zero, or_iff_right hx.ne']
  have h : wave e (sin u) = wave e 0 ↔ sin u = 0 := (mono he hu).injective.eq_iff
  simpa only [origin] using h

theorem magnitude (he : 0 < e) (hu : e < 1) (z : ℝ) :
    |wave e z| = wave e |z| := by
  rcases le_total 0 z with hz|hz
  · have hw := (mono he hu).monotone hz
    rw [origin] at hw
    rw [abs_of_nonneg hw, abs_of_nonneg hz]
  · have hw := (mono he hu).monotone hz
    rw [origin] at hw
    rw [abs_of_nonpos hw, abs_of_nonpos hz, odd]

theorem bound (hx : 0 < x) (he : 0 < e) (hu : e < 1) (u : ℝ) :
    |x*wave e (sin u)| ≤ gain x e := by
  rw [abs_mul, abs_of_pos hx, magnitude he hu, ← at_one]
  exact mul_le_mul_of_nonneg_left ((mono he hu).monotone (abs_sin_le_one u)) hx.le

theorem peak_iff (hx : 0 < x) (he : 0 < e) (hu : e < 1) (u : ℝ) :
    |x*wave e (sin u)| = gain x e ↔ cos u = 0 := by
  rw [abs_mul, abs_of_pos hx, magnitude he hu, ← at_one,
    mul_right_inj' hx.ne', (mono he hu).injective.eq_iff]
  have h : |sin u|^2 + cos u^2 = 1 := by rw [sq_abs, sin_sq_add_cos_sq]
  constructor
  · intro h₁
    nlinarith
  · intro h₀
    nlinarith [abs_nonneg (sin u)]

end
end R2D210.Signal
