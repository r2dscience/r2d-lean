import R2D192.Comparison
import Mathlib.Data.Real.Sqrt

/-!
# Classification of a homogeneous joint comparison

The mean and the contrast are specified only on positive calibrated pairs
of product P². Positive common rescaling extends that restriction to every
pair of nonzero magnitudes. Simultaneous reversal and the two separate
calibrations supply the remaining arguments. No differentiability or
polynomial form of the joint score is assumed.
-/

noncomputable section
namespace R2D192

/-- The dimensionless coefficient in the contrast is 4r. -/
structure Calibrated (J : ℝ → ℝ → ℝ) (P r : ℝ) : Prop where
  first : ∀ a, J a 0 = a^2
  second : ∀ b, J 0 b = b^2
  reverse : ∀ a b, J (-a) (-b) = J a b
  scale : ∀ t : ℝ, 0 < t → ∀ a b, J (t*a) (t*b) = t^2 * J a b
  mean : ∀ q g : ℝ, 0 < q → 0 < g → q*g = P^2 →
    J q g + J (-q) g = 2*(q^2+g^2)
  contrast : ∀ q g : ℝ, 0 < q → 0 < g → q*g = P^2 →
    J q g - J (-q) g = 4*r*P^2

variable {J : ℝ → ℝ → ℝ} {P r : ℝ}

/-- Agreement of the sum and the difference fixes both scores. -/
theorem calibrated_pair (h : Calibrated J P r) {q g : ℝ}
    (hq : 0 < q) (hg : 0 < g) (prod : q*g = P^2) :
    J q g = joint r q g ∧ J (-q) g = joint r (-q) g := by
  have hs := (h.mean q g hq hg prod).trans (joint_average r q g).symm
  have hd := h.contrast q g hq hg prod
  rw [← prod, ← joint_contrast] at hd
  constructor <;> linarith only [hs, hd]

theorem joint_scale (t r a b : ℝ) : joint r (t*a) (t*b) = t^2 * joint r a b := by
  unfold joint
  ring

/-- Each positive ray in the first quadrant meets the calibrated set. -/
theorem scaled_pair (hp : 0 < P) (h : Calibrated J P r) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    J x y = joint r x y ∧ J (-x) y = joint r (-x) y := by
  let t := Real.sqrt (P^2 / (x*y))
  have he : 0 < P^2 / (x*y) := div_pos (sq_pos_of_pos hp) (mul_pos hx hy)
  have ht : 0 < t := Real.sqrt_pos.mpr he
  have prod : (t*x)*(t*y) = P^2 := by
    calc
      _ = t^2*(x*y) := by ring
      _ = P^2 := by
        rw [show t^2 = P^2 / (x*y) from Real.sq_sqrt he.le,
          div_mul_cancel₀ _ (mul_pos hx hy).ne']
  obtain ⟨h₁, h₂⟩ := calibrated_pair h (mul_pos ht hx) (mul_pos ht hy) prod
  rw [h.scale t ht, joint_scale] at h₁
  rw [← mul_neg, h.scale t ht, joint_scale] at h₂
  exact ⟨mul_left_cancel₀ (sq_pos_of_pos ht).ne' h₁,
         mul_left_cancel₀ (sq_pos_of_pos ht).ne' h₂⟩

/-- The formula applies to all signed inputs, including both axes. -/
theorem classify_joint (hp : 0 < P) (h : Calibrated J P r) : J = joint r := by
  have upper (a b : ℝ) (hb : 0 < b) : J a b = joint r a b := by
    rcases lt_trichotomy 0 a with ha | ha | ha
    · exact (scaled_pair hp h ha hb).1
    · rw [← ha, h.second, (joint_axes r b).2]
    · simpa only [neg_neg] using (scaled_pair hp h (neg_pos.mpr ha) hb).2
  funext a b
  rcases lt_trichotomy 0 b with hb | hb | hb
  · exact upper a b hb
  · rw [← hb, h.first, (joint_axes r a).1]
  · rw [← h.reverse a b, upper (-a) (-b) (neg_pos.mpr hb), (joint_symmetries r a b).2]

theorem calibration_iff_joint (hp : 0 < P) : Calibrated J P r ↔ J = joint r := by
  refine ⟨classify_joint hp, ?_⟩
  rintro rfl
  exact ⟨fun a => (joint_axes r a).1, fun b => (joint_axes r b).2,
    fun a b => (joint_symmetries r a b).2, fun t _ a b => joint_scale t r a b,
    fun q g _ _ _ => joint_average r q g,
    fun q g _ _ hg => by rw [joint_contrast, hg]⟩

/-- Within this class, a single subtraction test suffices for every
common additive continuation. -/
theorem cancellation_iff_same (hp : 0 < P) (h : Calibrated J P r) :
    J (-P) P = 0 ↔ SameAfter J P := by
  have hs := h.mean P P hp hp (sq P).symm
  have he : J P P + J (-P) P = 4*P^2 := by linarith only [hs]
  rw [← null_iff_four he, classify_joint hp h, duplicate_iff_full hp]

theorem coefficient_bounds (hp : 0 < P) (h : Calibrated J P r)
    (residual : 0 ≤ J (-P) P) (rise : 0 ≤ J P P - J (-P) P) :
    0 ≤ r ∧ r ≤ 1 := by
  rw [h.contrast P P hp hp (sq P).symm] at rise
  rw [classify_joint hp h, joint_residual] at residual
  have low := nonneg_of_mul_nonneg_left rise (sq_pos_of_pos hp)
  have high := nonneg_of_mul_nonneg_left residual (sq_pos_of_pos hp)
  constructor <;> linarith only [low, high]

end R2D192
