import R2D212.Signs
import R2D212.FixedTime
import R2D212.Turns

/-! ## From the common clock to the retained distinctions
These are implications within the spherical family at fixed turns. No time,
position, or error bar from a radio observation is assumed in this module. -/
namespace R2D212.Shell
open Real R2D212.Clock Filter
open scoped Topology
set_option autoImplicit false
noncomputable section

variable {x e K : ℝ}

def time (x e K a : ℝ) := elapsed e (profile (base x K) (weight x K) x a)
def fraction (x e K : ℝ) := elapsed e (base x K) (π/2) / elapsed e (base x K) (2*π)

theorem physical_scale (h : Band x e) {p μ : ℝ} (hp : 0 < p) (hm : 0 < μ) :
    0 < √(p^3/μ) * √(R2D212.Turns.disc x e) := by
  have h₁ : 0 < 1-2*x-2*e*x := by nlinarith [h.hx, h.ecc, h.cap]
  have h₂ : 0 < 1-2*x+2*e*x := by nlinarith [h.cap, h.hx, h.he]
  apply mul_pos (sqrt_pos_of_pos (by positivity)) (sqrt_pos_of_pos _)
  unfold R2D212.Turns.disc
  linarith only [mul_pos h₁ h₂]

theorem reciprocal (h : Band x e) (K t : ℝ) :
    time x e K 0 t = elapsed e (base x K) t := by
  rw [time, elapsed_affine (base_continuous h K) (clock_continuous h K), zero_mul, add_zero]

theorem later_and_sooner (h : Band x e) (hk : 0 < K) {a : ℝ} (ha : 0 < a) :
    time x e K 0 (π/2) < time x e K a (π/2) ∧
    time x e K a (2*π) < time x e K 0 (2*π) := by
  obtain ⟨ho, ht⟩ := two_shifts (base_continuous h K) (clock_continuous h K) x a
  rw [reciprocal h, reciprocal h]
  unfold time
  rw [ho, ht]
  exact opposite_changes _ _ (outward_pos h hk) (period_neg h hk) ha

/-- The received interval has a nonvanishing coefficient. -/
theorem contrast_coefficient (h : Band x e) (hk : 0 < K) :
    2 * (fraction x e K * periodCoefficient x e (weight x K)
      - outwardCoefficient x e (weight x K)) < 0 := by
  apply contrast_negative _ (outward_pos h hk) (period_neg h hk)
  exact div_pos (elapsed_pos h hk (half_pos pi_pos))
    (elapsed_pos h hk (mul_pos (by norm_num) pi_pos))

/-- From the integral definitions alone, for arbitrary perihelion epoch. -/
theorem recover_from_times (h : Band x e) (hk : 0 < K) (a epoch : ℝ) :
    let t := time x e K a
    let f := fraction x e K
    contrast f (t (2*π)) (epoch+t (π/2)) (epoch+t (3*π/2)) /
      (2 * (f * periodCoefficient x e (weight x K) -
        outwardCoefficient x e (weight x K))) = a := by
  have ht := elapsed_pos h hk (mul_pos (by norm_num : (0:ℝ)<2) pi_pos)
  exact recover_parameter (div_pos (elapsed_pos h hk (half_pos pi_pos)) ht)
    (outward_pos h hk) (period_neg h hk) (two_crossings
      (base_continuous h K) (clock_continuous h K) ht.ne' x a epoch)

/-- Both first variations on any continuous local branch with the prescribed
elapsed time. In particular, the angular response has the same sign as the
fixed-mark gain and strictly smaller magnitude. -/
theorem same_time (h : Band x e) (hk : 0 < K) (p : ℝ) {χ : ℝ → ℝ}
    (hc : ContinuousAt χ 0) (hc0 : χ 0 = π/2)
    (ht : ∀ᶠ a in 𝓝 0, time x e K a (χ a) = time x e K 0 (π/2)) :
    let A := outwardCoefficient x e (weight x K)
    let w := weight x K 0
    HasDerivAt (fun a => p * angle x e a (χ a)) (p * (gain x e - A / w)) 0 ∧
    HasDerivAt (fun a => radius p e (χ a)) (-(p * e * A)/(w * D x 0)) 0 ∧
    0 < gain x e - A / w ∧ gain x e - A / w < gain x e := by
  have hw0 := weight_pos h hk (q := 0) (by norm_num) (by norm_num)
  have hd0 : 0 < D x 0 := one_div_pos.mpr (sqrt_pos_of_pos (by linarith [h.cap]))
  have hone : perturb (fun _ => 1) = P := by funext q; simp [perturb, P]
  have hc1 : Continuous (along e (perturb (fun _ => 1))) := by rw [hone]; exact P_continuous e
  have hg : outwardCoefficient x e (fun _ => 1) = gain x e := by
    rw [outwardCoefficient, hone, quarter_gain]
  rw [reciprocal h] at ht
  have hs := fixed_time_integrated p (D_continuous h) (base_continuous h K)
    (clock_continuous h K) hc1 hw0 hd0 rfl hg (outward_pos h hk)
      (clock_bound h hk) hc hc0 ht
  have ha (a : ℝ) : profile (D x) (fun _ => 1) x a = density x a := by
    funext q
    simp [profile, hone, density]
  simp only [ha] at hs
  exact hs

end
end R2D212.Shell
