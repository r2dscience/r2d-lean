import R2D208.Support

/-! # Comparisons at common resolution, and the conditional static reading
The bridge uses explicit equalities for the circular clock and the calibrated
support comparison. No gravitational law is postulated as a Lean axiom.
-/
namespace R2D208.Calibration
open R2D208.Binomial R2D208.Sphere Filter Real
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- One independent assignment per receiving label. -/
theorem rectangular (d n : ℕ) :
    Fintype.card (Fin n → Fin d) = d^n := by
  simp [Fintype.card_fun]

theorem elementary {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (B m 0:ℝ)^n / (B m 1:ℝ)^n = (1+1/(m:ℝ))^n := by
  rw [← div_pow]
  congr 1
  have h : (B m 1:ℝ) * (m+1:ℝ) = (B m 0:ℝ) * m := by
    exact_mod_cast (show B m 1 * (m+1) = B m 0 * m by simpa using B_step m 0)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : 0 < (B m 1:ℝ) := B_real hm
  field_simp
  linarith

variable {j k : ℕ → ℕ} {x y : ℝ}

theorem ratio (law : Native.Discrepancy) (hj : Scale j x) (hk : Scale k y)
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun m => (K m (k m):ℝ) / K m (j m)) atTop (𝓝 ((y/x)^2)) := by
  have t := (Native.single_mark law hk hy).div (Native.single_mark law hj hx) (by positivity)
  rw [show 4*π*y^2/(4*π*x^2)=(y/x)^2 by field_simp; ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact div_div_div_cancel_right₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0) _ _

theorem log_change (law : Native.Discrepancy) (hj : Scale j x) (hk : Scale k y)
    (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun m => log (K m (k m):ℝ) - log (K m (j m):ℝ))
      atTop (𝓝 (2*log (y/x))) := by
  have t := (ratio law hj hk hx hy).log (by positivity)
  rw [Real.log_pow, Nat.cast_ofNat] at t
  refine t.congr' ?_
  filter_upwards [eventual_size hj,eventual_size hk] with m a b
  exact Real.log_div (by exact_mod_cast (K_pos (show k m < m by omega)).ne')
    (by exact_mod_cast (K_pos (show j m < m by omega)).ne')

/-- Differentiating N² = 1 - 2μ/R yields R² N N' = μ.
The proper slope is N'/H. -/
theorem circular {R N dN H μ : ℝ} (hn : 0 < N) (hh : 0 < H)
    (h : R^2*N*dN = μ) : R^2*(dN/H) = μ/(N*H) := by
  rw [← h]
  field_simp
  ring

theorem identify {R N dN H μ f L : ℝ}
    (hn : 0 < N) (hh : 0 < H) (hμ : 0 < μ) (hl : 0 < L)
    (clock : R^2*N*dN = μ) :
    f*R^2*(dN/H) = L*μ ↔ N*H = f/L := by
  rw [mul_assoc, circular hn hh clock, ← mul_div_assoc, div_eq_iff (by positivity),
    eq_div_iff hl.ne']
  constructor
  · intro e
    apply mul_right_cancel₀ hμ.ne'
    rw [e]
    ring
  · intro e
    rw [← e]
    ring

/-- The common factor is fixed by the large-scale normalization. -/
theorem normalization {N H f : ℝ → ℝ} {L c μ : ℝ}
    (hn : Tendsto N atTop (𝓝 1)) (hh : Tendsto H atTop (𝓝 1))
    (hf : Tendsto f atTop (𝓝 L))
    (hc : ∀ᶠ s in atTop, f s*μ/(N s*H s) = c) : c = L*μ := by
  have ht := (hf.mul_const μ).div (hn.mul hh) (by norm_num)
  rw [one_mul, div_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr' hc)

theorem reciprocal_iff {N H f L : ℝ} (hl : 0 < L) (h : N*H = f/L) :
    N*H = 1 ↔ f = L := by rw [h, div_eq_one_iff_eq hl.ne']

theorem alternative {N H f : ℝ} (hn : 0 < N) (h : N*H = f/1) (he : f = N) :
    H = 1 := by
  rw [div_one, he] at h
  exact mul_left_cancel₀ hn.ne' (by rwa [mul_one])

theorem doubling_static {D : Set ℝ} {f N H : ℝ → ℝ} {L : ℝ}
    (hl : 0 < L) (hf : Tendsto f atTop (𝓝 L)) (hp : ∀ s ∈ D, 0 < s)
    (hc : ∀ s ∈ D, 2*s ∈ D) (h : ∀ s ∈ D, N s*H s = f s/L) :
    (∀ s ∈ D, Scaling.support f (2*s) = 2*Scaling.support f s) ↔
    (∀ s ∈ D, N s*H s = 1) := by
  rw [Scaling.calibration hf hp hc]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [reciprocal_iff hl (h s hs), Scaling.support]
  have hs' := hp s hs
  exact mul_right_inj' (by positivity)

end
end R2D208.Calibration
