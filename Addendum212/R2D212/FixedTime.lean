import R2D212.Clock
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Equal-time readings of the outward passage

The branch χ is assumed continuous near the reference parameter in the
sense of continuity at zero, and it satisfies the constant-time equation
locally. Its first derivative is *derived* by differentiating the local
inverse. We do not need a globally invertible radial phase.
-/

namespace R2D212.Clock
open Real Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem elapsed_derivative {e : ℝ} {F : ℝ → ℝ}
    (hF : Continuous (along e F)) :
    HasDerivAt (elapsed e F) (F 0) (π / 2) := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable (0 : ℝ) (π / 2))
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hz : along e F (π / 2) = F 0 := by simp [along]
  rw [hz] at h
  exact h

/-- To change the radial mark but keep elapsed time fixed, solve first
for the parameter as a function of the mark. -/
theorem fixed_phase {χ U Z : ℝ → ℝ} {v z : ℝ}
    (hc : ContinuousAt χ 0) (hv : v ≠ 0) (hZ : Z (χ 0) ≠ 0)
    (hu : HasDerivAt U v (χ 0)) (hz : HasDerivAt Z z (χ 0))
    (ht : ∀ᶠ a in 𝓝 0, U (χ a) + a * Z (χ a) = U (χ 0)) :
    HasDerivAt χ (-Z (χ 0) / v) 0 := by
  let invTime := fun r => (U (χ 0) - U r) / Z r
  have hi : HasDerivAt invTime (-v / Z (χ 0)) (χ 0) := by
    have h := (hu.const_sub (U (χ 0))).div hz hZ
    have he : ((-v) * Z (χ 0) - (U (χ 0) - U (χ 0)) * z) / Z (χ 0) ^ 2 =
        -v / Z (χ 0) := by
      field_simp
      ring
    rw [he] at h
    exact h
  have hn : ∀ᶠ a in 𝓝 0, Z (χ a) ≠ 0 :=
    (hz.continuousAt.comp hc).eventually_ne hZ
  have hleft : ∀ᶠ a in 𝓝 0, invTime (χ a) = a := by
    filter_upwards [hn, ht] with a ha ht'
    exact (div_eq_iff ha).mpr (by linarith only [ht'])
  have h := hi.of_local_left_inverse hc (div_ne_zero (neg_ne_zero.mpr hv) hZ) hleft
  rw [inv_div, div_neg, ← neg_div] at h
  exact h

/-- Apply the inverse calculation to the integrated clock profile.
Here F(0) is the time per mark at the crossing, equal to w_c D_c. -/
theorem profile_fixed_phase {χ F w : ℝ → ℝ} {e x : ℝ}
    (hc : ContinuousAt χ 0) (hc0 : χ 0 = π / 2)
    (hF : Continuous (along e F)) (hw : Continuous (along e (perturb w)))
    (hv : F 0 ≠ 0) (hA : 0 < outwardCoefficient x e w)
    (ht : ∀ᶠ a in 𝓝 0, elapsed e (profile F w x a) (χ a) = elapsed e F (π / 2)) :
    HasDerivAt χ (-(outwardCoefficient x e w) / F 0) 0 := by
  let Z := fun r => x * elapsed e (perturb w) r
  have hz : HasDerivAt Z (x * perturb w 0) (χ 0) := by
    rw [hc0]
    exact (elapsed_derivative hw).const_mul _
  have hu : HasDerivAt (elapsed e F) (F 0) (χ 0) := by
    rw [hc0]
    exact elapsed_derivative hF
  have h0 : Z (χ 0) = outwardCoefficient x e w := by rw [hc0]; rfl
  rw [← h0]
  apply fixed_phase hc hv (by rw [h0]; exact ne_of_gt hA) hu hz
  filter_upwards [ht] with a ha
  rw [elapsed_affine hF hw] at ha
  rw [hc0]
  exact ha

/-- Chain and product rules for the angle swept along a moving mark. -/
theorem angle_along_branch {χ Φ J : ℝ → ℝ} {r D j : ℝ}
    (hc : HasDerivAt χ r 0) (hΦ : HasDerivAt Φ D (χ 0))
    (hJ : HasDerivAt J j (χ 0)) :
    HasDerivAt (fun a => Φ (χ a) + a * J (χ a)) (J (χ 0) + D * r) 0 := by
  have h := (hΦ.comp 0 hc).add ((hasDerivAt_id' (0 : ℝ)).mul (hJ.comp 0 hc))
  simpa only [Function.comp_apply, one_mul, zero_mul, add_zero, zero_add, add_comm] using h

def radius (p e t : ℝ) := p / (1 + e * cos t)

theorem radius_at_crossing (p e : ℝ) :
    HasDerivAt (radius p e) (p * e) (π / 2) := by
  have hc := ((Real.hasDerivAt_cos (π / 2)).const_mul e).const_add (1 : ℝ)
  have h := (hasDerivAt_const (π / 2) p).div hc (by simp)
  simpa [radius] using h

theorem reduced_angle {A w g : ℝ} (hw : 0 < w) (hA : 0 < A) (h : A < w * g) :
    0 < g - A / w ∧ g - A / w < g := by
  exact ⟨sub_pos.mpr ((div_lt_iff₀ hw).mpr (by rw [mul_comm]; exact h)),
    sub_lt_self _ (div_pos hA hw)⟩

/-- Theorem 212.6. The derivative of the branch can be supplied by
profile_fixed_phase. The angle per mark at the reference crossing is D. -/
theorem fixed_time {χ Φ J : ℝ → ℝ} {D A w g j : ℝ} (p e : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hA : 0 < A) (hag : A < w * g)
    (hc0 : χ 0 = π / 2) (hc : HasDerivAt χ (-A / (w * D)) 0)
    (hΦ : HasDerivAt Φ D (π / 2)) (hJ : HasDerivAt J j (π / 2))
    (hg : J (π / 2) = g) :
    HasDerivAt (fun a => p * (Φ (χ a) + a * J (χ a))) (p * (g - A / w)) 0 ∧
    HasDerivAt (fun a => radius p e (χ a)) (-(p * e * A) / (w * D)) 0 ∧
    0 < g - A / w ∧ g - A / w < g := by
  have h := angle_along_branch hc (by rw [hc0]; exact hΦ : HasDerivAt Φ D (χ 0))
    (by rw [hc0]; exact hJ : HasDerivAt J j (χ 0))
  rw [hc0, hg] at h
  have he : g + D * (-A / (w * D)) = g - A / w := by
    field_simp
    ring
  rw [he] at h
  have hr := (radius_at_crossing p e).comp_of_eq 0 hc hc0.symm
  rw [show p * e * (-A / (w * D)) = -(p * e * A) / (w * D) by ring] at hr
  exact ⟨h.const_mul p, hr, reduced_angle hw hA hag⟩

/-- The comparison of the two integrated profiles. D is the reciprocal
angular density, w is time per angle, g is the outward gain and A is
the outward clock shift. A continuous local fixed-time branch is input.
No derivative of that branch is assumed. -/
theorem fixed_time_integrated {χ D w : ℝ → ℝ} {e x A g : ℝ} (p : ℝ)
    (hD : Continuous (along e D))
    (hF : Continuous (along e (fun q => D q * w q)))
    (hw : Continuous (along e (perturb w)))
    (hP : Continuous (along e (perturb (fun _ => 1))))
    (hw0 : 0 < w 0) (hD0 : 0 < D 0)
    (ha : outwardCoefficient x e w = A)
    (hg : outwardCoefficient x e (fun _ => 1) = g)
    (hA : 0 < A) (hag : A < w 0 * g)
    (hc : ContinuousAt χ 0) (hc0 : χ 0 = π / 2)
    (ht : ∀ᶠ a in 𝓝 0, elapsed e (profile (fun q => D q * w q) w x a) (χ a)
        = elapsed e (fun q => D q * w q) (π / 2)) :
    HasDerivAt (fun a => p * elapsed e (profile D (fun _ => 1) x a) (χ a))
      (p * (g - A / w 0)) 0 ∧
    HasDerivAt (fun a => radius p e (χ a)) (-(p * e * A) / (w 0 * D 0)) 0 ∧
    0 < g - A / w 0 ∧ g - A / w 0 < g := by
  have hχ := profile_fixed_phase hc hc0 hF hw (mul_pos hD0 hw0).ne'
      (ha.symm ▸ hA) ht
  change HasDerivAt χ (-(outwardCoefficient x e w) / (D 0 * w 0)) 0 at hχ
  rw [ha, mul_comm (D 0)] at hχ
  have hJ := (elapsed_derivative hP).const_mul x
  have h := fixed_time p e hw0 hD0 hA hag hc0 hχ (elapsed_derivative hD) hJ hg
  simp only [elapsed_affine hD hP]
  exact h

end
end R2D212.Clock
