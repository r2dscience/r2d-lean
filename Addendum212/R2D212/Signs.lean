import R2D212.Shell

/-! ## Signs from the radial law, without numerical quadrature
On the outward quarter, the density P is positive except at the crossing.
At each positive mark the near clock is strictly lighter than the far clock.
Use the initial endpoint as the witness of strict inequality for the integrals. -/
namespace R2D212.Shell
open Real R2D212.Clock intervalIntegral
set_option autoImplicit false
noncomputable section

variable {x e K : ℝ}

theorem pa_pos {q : ℝ} (hq : 0 < q) (hu : q < 1) : 0 < P q := by
  unfold P
  have h : 0 < q * (1-q) * (1+q) :=
    mul_pos (mul_pos hq (sub_pos.mpr hu)) (by linarith)
  linarith

theorem first_quarter (h : Band x e) {u : ℝ} (hu : u ∈ Set.Ioc 0 (π/2)) :
    0 ≤ mark e u := mul_nonneg h.he.le
      (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos, hu.1]) hu.2)

theorem clock_continuous (h : Band x e) (K : ℝ) :
    Continuous (along e (perturb (weight x K))) :=
  (P_continuous e).mul (weight_continuous h K)

theorem clock_reflected (h : Band x e) (K : ℝ) :
    Continuous (fun u => weight x K (-(mark e u))) := by
  have hr : Continuous (fun u => along e (weight x K) (π-u)) :=
    (weight_continuous h K).comp (continuous_const.sub continuous_id)
  simp only [opposite_mark] at hr
  exact hr

theorem outward_pos (h : Band x e) (hk : 0 < K) :
    0 < outwardCoefficient x e (weight x K) := by
  apply mul_pos h.hx
  apply integral_pos (half_pos pi_pos) (clock_continuous h K).continuousOn
  · intro u hu
    obtain ⟨hl, hr⟩ := mark_bounds h u
    apply mul_nonneg _ (weight_pos h hk hl hr).le
    rcases (first_quarter h hu).eq_or_lt with he | hp
    · change 0 ≤ P (mark e u)
      rw [← he]
      norm_num [P]
    exact (pa_pos hp hr).le
  · refine ⟨0, ⟨le_rfl, (half_pos pi_pos).le⟩, ?_⟩
    simp only [along, perturb, cos_zero, mul_one]
    exact mul_pos (pa_pos h.he h.ecc) (weight_pos h hk (by linarith [h.he]) h.ecc)

theorem period_neg (h : Band x e) (hk : 0 < K) :
    periodCoefficient x e (weight x K) < 0 := by
  unfold periodCoefficient
  apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) h.hx)
  rw [← neg_pos, ← integral_neg]
  have hc : Continuous (fun u => -(P (mark e u) *
      (weight x K (mark e u) - weight x K (-(mark e u))))) :=
    ((P_continuous e).mul ((weight_continuous h K).sub (clock_reflected h K))).neg
  apply integral_pos (half_pos pi_pos) hc.continuousOn
  · intro u hu
    rcases (first_quarter h hu).eq_or_lt with he | hp
    · simp [← he, P]
    have hr := (mark_bounds h u).2
    have hw : weight x K (mark e u) < weight x K (-(mark e u)) :=
      weight_order h hk (by linarith) (by linarith) hr
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (pa_pos hp hr) (sub_neg.mpr hw))).le
  · refine ⟨0, ⟨le_rfl, (half_pos pi_pos).le⟩, ?_⟩
    simp only [mark, cos_zero, mul_one]
    have hw : weight x K e < weight x K (-e) :=
      weight_order h hk (by linarith [h.ecc]) (by linarith [h.he]) h.ecc
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pa_pos h.he h.ecc) (sub_neg.mpr hw))

theorem clock_bound (h : Band x e) (hk : 0 < K) :
    outwardCoefficient x e (weight x K) < weight x K 0 * gain x e := by
  rw [← quarter_gain, mul_left_comm (weight x K 0)]
  apply mul_lt_mul_of_pos_left _ h.hx
  unfold elapsed
  rw [← integral_const_mul]
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt (half_pos pi_pos)
    (clock_continuous h K).continuousOn (continuous_const.mul (P_continuous e)).continuousOn
  · intro u hu
    change P (mark e u) * weight x K (mark e u) ≤ weight x K 0 * P (mark e u)
    rw [mul_comm (weight x K 0)]
    rcases (first_quarter h hu).eq_or_lt with he | hp
    · rw [← he]
    have hr := (mark_bounds h u).2
    exact mul_le_mul_of_nonneg_left (weight_order h hk (by norm_num) hp hr).le (pa_pos hp hr).le
  · refine ⟨0, ⟨le_rfl, (half_pos pi_pos).le⟩, ?_⟩
    simp only [along, cos_zero, mul_one, perturb]
    rw [mul_comm (weight x K 0)]
    exact mul_lt_mul_of_pos_left (weight_order h hk (by norm_num) h.he h.ecc)
      (pa_pos h.he h.ecc)

def base (x K q : ℝ) := D x q * weight x K q

theorem base_continuous (h : Band x e) (K : ℝ) : Continuous (along e (base x K)) :=
  (D_continuous h).mul (weight_continuous h K)

theorem elapsed_pos (h : Band x e) (hk : 0 < K) {t : ℝ} (ht : 0 < t) :
    0 < elapsed e (base x K) t := by
  have pos (u : ℝ) : 0 < along e (base x K) u :=
    mul_pos (one_div_pos.mpr (sqrt_pos_of_pos (radicand h u)))
      (weight_pos h hk (mark_bounds h u).1 (mark_bounds h u).2)
  exact integral_pos ht (base_continuous h K).continuousOn (fun u _ => (pos u).le)
    ⟨0, ⟨le_rfl, ht.le⟩, pos _⟩

end
end R2D212.Shell
