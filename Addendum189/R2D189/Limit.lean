import R2D189.Replication

/-! Passing from finite comparisons to equality. The bound vanishes after division
by the square root of the number of independent copies. -/
noncomputable section
namespace R2D189
open Real Filter Topology

theorem alphabet_limit {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => log (alphabet h n) / n) atTop (𝓝 h) := by
  have high : Tendsto (fun n : ℕ => h + log 2 / (n:ℝ)) atTop (𝓝 h) := by
    simpa using (tendsto_const_nhds (x := h)).add
      ((tendsto_const_nhds (x := log 2)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
      (by rw [mul_comm]; exact (alphabet_bounds hh n).1)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : (0:ℝ) < n := by positivity
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, div_mul_cancel₀ _ hp.ne', mul_comm h]
    exact (alphabet_bounds hh n).2

theorem error_limit {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ => (log 6 + √((n:ℝ) * v)) / n) atTop (𝓝 0) := by
  have div0 (a : ℝ) : Tendsto (fun n : ℕ => a / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log 6 / (n:ℝ) + √(v / (n:ℝ))) atTop (𝓝 0) := by
    simpa using (div0 (log 6)).add (div0 v).sqrt
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < n := by positivity
  have he : v / n = (n:ℝ) * v / (n:ℝ)^2 := by field_simp; ring
  rw [add_div, he, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]

/-- Normalization retains the exact distance from each point to the common reading. -/
theorem comparison_bound {a b c n u v e : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (ha' : a^2 = n * u) (hb' : b^2 = n * v + c)
    (hd : |a-b| ≤ 2 * √e) :
    |√u - √(v + c/n)| ≤ 2 * √(e/n) := by
  have hu : u = a^2 / n := (eq_div_iff hn.ne').mpr (by rw [ha',mul_comm])
  have hv : v+c/n = b^2 / n := (eq_div_iff hn.ne').mpr (by
    rw [add_mul, div_mul_cancel₀ _ hn.ne', hb',mul_comm v])
  rw [hu,hv, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq ha, Real.sqrt_sq hb, ← sub_div, abs_div, abs_of_nonneg (sqrt_nonneg _),
    Real.sqrt_div he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hd (sqrt_nonneg _)

/-- No equality is assumed for the unreplicated comparison. -/
theorem comparison_limit {h v u d : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (hd : 0 ≤ d)
    (bounds : ∀ n : ℕ, 0 < n →
      |√u - √(d + log (alphabet h n)/n)| ≤
        2 * √((log 6 + √((n:ℝ)*v))/n)) :
    d = u - h := by
  have left := ((tendsto_const_nhds (x := √u)).sub
    ((tendsto_const_nhds (x := d)).add (alphabet_limit hh)).sqrt).abs
  have right := (tendsto_const_nhds (x := (2:ℝ))).mul (error_limit hv).sqrt
  have eq : |√u - √(d + h)| ≤ 0 := by
    have p := le_of_tendsto_of_tendsto left right
      (Filter.eventually_atTop.2 ⟨1, fun n hn => bounds n hn⟩)
    simpa using p
  have r := congrArg (fun x : ℝ => x^2)
    (sub_eq_zero.mp (abs_nonpos_iff.mp eq))
  dsimp at r
  rw [Real.sq_sqrt hu, Real.sq_sqrt (add_nonneg hd hh)] at r
  linarith

end R2D189
