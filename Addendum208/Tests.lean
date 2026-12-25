import R2D208
open R2D208 Binomial Filter Real
open scoped Topology

-- Four ordered binary places, two native thresholds.
example : (B 2 0, B 2 1, B 2 2) = (6, 4, 1) := by decide
example : threshold 2 1 = 144 := Opening.threshold_pair.1
example : threshold 2 2 = 36 := Opening.threshold_pair.2
example : K 2 0 = 1 := Opening.first_band.1
example : K 2 1 = 26 := Opening.first_band.2
example : (1,0,0) ∈ shell 2 1 := representative (by decide)
example : (1,1,1) ∈ shell 2 1 := by decide
example : (-1,-1,-1) ∈ shell 2 1 := by decide
example : (2,0,0) ∉ shell 2 1 := by decide
example : (0,0,0) ∉ shell 2 1 := by decide
example : 26^6 / 2 = (154457888 : ℕ) := Opening.surrounding_count

-- At one native mark, with the only analytic premise displayed.
example {j : ℕ → ℕ} (h : Native.Discrepancy) (hj : Sphere.Scale j 1) :
    Tendsto (fun m => (K m (j m):ℝ) / m) atTop (𝓝 (4*π)) := by
  simpa using Native.single_mark h hj (by norm_num)
example {j : ℕ → ℕ} (h : Sphere.Scale j 1) :
    Tendsto (fun m => q m (j m)) atTop (𝓝 1) := by
  simpa using Native.deficit h
example : deriv Reference.C3 1 / deriv Reference.C1 1 = 4*Reference.C2 1 :=
  Reference.four_projections (by norm_num)
example : √((3:ℝ)^2 * (4*π*2^2)/(4*π)) = 3*2 :=
  Support.calibrated_area (by norm_num) (by norm_num)

-- All possible positions of the unused gap are valid.
example (i : Fin 6) : Endpoints.Admissible 6 (fun j => i.val < j) := Endpoints.at_cut i
example : ∃ A B : Cuts.Tuple (fun _ : Example.Site => Example.Label ⟨2,1,by decide,by decide⟩) → Bool, (∀ T : Finset Example.Site, T.card ≤ 3 → ∀ x, Example.count A T x = Example.count B T x) ∧ (∀ i, Cuts.fraction (Example.admitted A) i = 1/2 ∧ Cuts.fraction (Example.admitted B) i = (if i ∈ Example.support then 1/2 else 1)) := Example.counterexample (fun _ => ⟨2,1,by decide,by decide⟩)
example : Exchange.Pass (fun x y => (x+y)/2) := Exchange.arithmetic_passes
example : ¬ Exchange.Pass Exchange.rms := Exchange.quadratic_fails
example : Scaling.oscillation 1 = 1 := Scaling.oscillation_values.1
example : Scaling.oscillation (√2) = 1/2 := Scaling.oscillation_values.2
example : 2 * Scaling.support Scaling.drift 1 < Scaling.support Scaling.drift (2*1) :=
  Scaling.drift_fails (by norm_num)
example : Tendsto (fun s => Scaling.defect Scaling.drift s / √s) atTop (𝓝 0) :=
  Scaling.drift_sharp

-- One rectangular comparison, a relative area, and two possible calibrations.
example : Fintype.card (Fin 4 → Fin 3) = 3^4 := Calibration.rectangular 3 4
example : (B 2 0:ℝ)^3 / (B 2 1:ℝ)^3 = (1+1/(2:ℝ))^3 :=
  Calibration.elementary (by decide) 3
example {j k : ℕ → ℕ} (law : Native.Discrepancy) (hj : Sphere.Scale j 1)
    (hk : Sphere.Scale k 2) :
    Tendsto (fun m => (K m (k m):ℝ) / K m (j m)) atTop (𝓝 4) := by
  have h := Calibration.ratio law hj hk (by norm_num) (by norm_num)
  norm_num at h
  exact h
example {N H : ℝ} (h : N*H = (1/2)/(1/2)) : N*H = 1 :=
  (Calibration.reciprocal_iff (by norm_num) h).mpr rfl
example {N H : ℝ} (hn : 0 < N) (h : N*H = N/1) : H = 1 :=
  Calibration.alternative hn h rfl
