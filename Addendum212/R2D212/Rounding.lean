import R2D212.Pooling

/-! # Conditional checks using the printed RMS values

All errors are lengths in metres. These intervals describe rounding of
computed scores. They carry no premise about the size of tracking errors.
-/

namespace R2D212.Passage
noncomputable section
set_option autoImplicit false
variable {J : Type*}

/-- A strict comparison of two scores implies positive response weight. -/
theorem endpoint_order (p : Scores) (x y : ℝ) (h : p.rms x < p.rms y) :
    0 < p.weight ∧ p.rms x ^ 2 < p.rms y ^ 2 := by
  constructor
  · exact lt_of_le_of_ne p.weight_nonneg fun hz => h.ne (p.inactive hz.symm x y)
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr h

theorem near_center_pos (p : Scores) (h : p.rms 1 < p.rms (-1)) :
    0 < p.weight ∧ 0 < p.center := by
  obtain ⟨hw, hs⟩ := endpoint_order p _ _ h
  refine ⟨hw, lt_of_mul_lt_mul_left ?_ (sq_nonneg p.gain)⟩
  linarith only [hs, p.rms_difference 1 (-1)]

theorem near_center_neg (p : Scores) (h : p.rms (-1) < p.rms 1) :
    0 < p.weight ∧ p.center < 0 := by
  obtain ⟨hw, hs⟩ := endpoint_order p _ _ h
  refine ⟨hw, lt_of_mul_lt_mul_left ?_ (sq_nonneg p.gain)⟩
  linarith only [hs, p.rms_difference 1 (-1)]

/-- Enough separation in squared residuals puts 0.02 inside the pooled
interval and both unit endpoints outside it. -/
theorem center_between (p : Scores)
    (h₀ : p.rms 0 < p.rms 1) (hs : 51 * p.rms 1 ^ 2 < 49 * p.rms (-1) ^ 2) :
    0 < p.weight ∧ 1 / 100 ≤ p.center ∧ p.center < 1 / 2 := by
  obtain ⟨hw, hh⟩ := endpoint_order p _ _ h₀
  refine ⟨hw, le_of_lt ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg p.gain)
    linarith only [hs, sq_nonneg (p.rms 0), p.rms_difference 1 0, p.rms_difference (-1) 0]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg p.gain)
  linarith only [hh, p.rms_difference 1 0]

/-- The half-centimetre rounding bands of the primary Mercury-only table
suffice. These inequalities are numerical inputs, not measurements by Lean.
Only the indicated one-sided edges of those bands are required. -/
theorem rounded_table_counts (s : Finset J) (p : J → Scores)
    (dec mar : J) (hd : dec ∈ s) (hm : mar ∈ s)
    (hdp : (p dec).rms 1 ≤ 3.875) (hdm : 5.145 ≤ (p dec).rms (-1))
    (hmp : 6.025 ≤ (p mar).rms 1) (hmm : (p mar).rms (-1) ≤ 5.725)
    (hp₀ : (pool s p).rms 0 ≤ 0.805)
    (hp₁ : 12.685 ≤ (pool s p).rms 1) (hp₂ : (pool s p).rms 1 ≤ 12.695)
    (hp₃ : 13.355 ≤ (pool s p).rms (-1)) :
    eachCount three id s p 0 = 1 ∧ pooledCount three id s p 0 = 1 ∧
    eachCount four id s p 0 = 1 ∧ pooledCount four id s p 0 = 2 := by
  obtain ⟨wd, cd⟩ := near_center_pos (p dec) (by linarith only [hdp, hdm])
  obtain ⟨wm, cm⟩ := near_center_neg (p mar) (by linarith only [hmp, hmm])
  have he := benchmark_each s p ⟨mar, hm, wm, cm.le⟩ ⟨dec, hd, wd, cd.le⟩
  have h₁ := (sq_le_sq₀ (show 0 ≤ (pool s p).rms 1 from Real.sqrt_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 12.695)).mpr hp₂
  have h₂ := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 13.355)
    (show 0 ≤ (pool s p).rms (-1) from Real.sqrt_nonneg _)).mpr hp₃
  obtain ⟨hw, hl, hr⟩ := center_between (pool s p)
    (by linarith only [hp₀, hp₁]) (by linarith only [h₁, h₂])
  have hp := benchmark_pool s p hw hl hr
  exact ⟨he.1, hp.1, he.2, hp.2⟩


/-- The three pooled RMS values alone bound the pooled minimizing parameter.
This is a rounding enclosure for the reported calculation. -/
theorem pooled_center_bounds (p : Scores)
    (hzero : 0.795 ≤ p.rms 0 ∧ p.rms 0 ≤ 0.805)
    (hplus : 12.685 ≤ p.rms 1 ∧ p.rms 1 ≤ 12.695)
    (hminus : 13.355 ≤ p.rms (-1) ∧ p.rms (-1) ≤ 13.365) :
    0.0254 < p.center ∧ p.center < 0.0262 := by
  have hz : 0 ≤ p.rms 0 := Real.sqrt_nonneg _
  have hp : 0 ≤ p.rms 1 := Real.sqrt_nonneg _
  have hm : 0 ≤ p.rms (-1) := Real.sqrt_nonneg _
  have z₁ := (sq_le_sq₀ (by norm_num) hz).mpr hzero.1
  have z₂ := (sq_le_sq₀ hz (by norm_num)).mpr hzero.2
  have p₁ := (sq_le_sq₀ (by norm_num) hp).mpr hplus.1
  have p₂ := (sq_le_sq₀ hp (by norm_num)).mpr hplus.2
  have m₁ := (sq_le_sq₀ (by norm_num) hm).mpr hminus.1
  have m₂ := (sq_le_sq₀ hm (by norm_num)).mpr hminus.2
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg p.gain)
    linarith only [z₁, p₂, m₁, p.rms_difference 1 0, p.rms_difference (-1) 0]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg p.gain)
  linarith only [z₂, p₁, m₂, p.rms_difference 1 0, p.rms_difference (-1) 0]

end
end R2D212.Passage
