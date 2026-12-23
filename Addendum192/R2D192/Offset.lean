import R2D192.Comparison

/-!
# One successful subtraction need not imply every common continuation

Use the Planck length as unit. The comparison agrees with the squared
sum on the calibrated locus |ab| = 1. Away from it, the coefficient of
the mixed term can vary without changing the balanced mean.
-/

noncomputable section
namespace R2D192

def variableMix (a b : ℝ) : ℝ := 1 / (1 + (|a*b| - 1)^2)

def varying (a b : ℝ) : ℝ := joint (variableMix a b) a b

theorem variableMix_bounds (a b : ℝ) : 0 < variableMix a b ∧ variableMix a b ≤ 1 := by
  unfold variableMix
  have h : 0 < 1 + (|a*b| - 1)^2 := by positivity
  exact ⟨one_div_pos.mpr h, (div_le_iff₀ h).mpr (by linarith [sq_nonneg (|a*b|-1)])⟩

theorem varying_nonnegative (a b : ℝ) : 0 ≤ varying a b := by
  obtain ⟨hp, hu⟩ := variableMix_bounds a b
  exact joint_nonnegative hp.le hu a b

theorem varying_axes (a : ℝ) : varying a 0 = a^2 ∧ varying 0 a = a^2 :=
  ⟨(joint_axes _ a).1, (joint_axes _ a).2⟩

theorem varying_symmetries (a b : ℝ) :
    varying a b = varying b a ∧ varying (-a) (-b) = varying a b := by
  have hx : variableMix b a = variableMix a b := by rw [variableMix, mul_comm b a, variableMix]
  have hn : variableMix (-a) (-b) = variableMix a b := by simp [variableMix]
  unfold varying
  rw [hx, hn]
  exact joint_symmetries _ _ _

theorem variableMix_reverse (a b : ℝ) : variableMix (-a) b = variableMix a b := by
  simp [variableMix]

theorem varying_average (a b : ℝ) :
    varying a b + varying (-a) b = 2*(a^2+b^2) := by
  unfold varying
  rw [variableMix_reverse, joint_average]

theorem varying_contrast {q g : ℝ} (fixed : q*g = 1) :
    varying q g - varying (-q) g = 4 := by
  unfold varying
  rw [variableMix_reverse, joint_contrast, variableMix, fixed]
  norm_num

theorem varying_cancels : varying (-1) 1 = 0 := by
  norm_num [varying, variableMix, joint]

/-- The change (2,0) distinguishes the two units even after (−1,0) failed to. -/
theorem varying_separates : varying 3 0 = 9 ∧ varying 2 1 = 7 := by
  norm_num [varying, variableMix, joint]

theorem varying_not_same : ¬SameAfter varying 1 := by
  intro h
  have e := h 2 0
  norm_num at e
  linarith [varying_separates.1, varying_separates.2]

theorem varying_not_homogeneous :
    ¬∀ (t : ℝ), 0 < t → ∀ a b, varying (t*a) (t*b) = t^2 * varying a b := by
  intro h
  have e := h 2 (by norm_num) (-1) 1
  norm_num [varying, variableMix, joint] at e

end R2D192
