import R2D210.Orbit

/-! # The shell correction transported to the mean over one return

The compactness at a shell is t=m/R. The ratio of the mean completion
fraction to its far value is 1 + t*b(t). Only the restriction to a
neighborhood of zero on the positive axis is used in the limit.
-/
namespace R2D210.Profile
noncomputable section
open Real Filter Topology R2D210.Orbit
set_option autoImplicit false

def t (x e u : ℝ) := x*(1+q e u)
def frac (b : ℝ → ℝ) (s : ℝ) := 1+s*b s
def kernel (b : ℝ → ℝ) (z : ℝ × ℝ) := b z.1 / √(1-z.2)
def adjust (b : ℝ → ℝ) (x e u : ℝ) :=
  (1+q e u)*kernel b (t x e u,v x e u)
def turn (C : ℝ → ℝ) (x e : ℝ) :=
  avg (fun u => C (t x e u)/√(1-v x e u)-1)

variable {b : ℝ → ℝ} {x e : ℝ}

theorem ct (x e : ℝ) : Continuous (t x e) :=
  continuous_const.mul (continuous_const.add (cq e))

theorem cadj (hb : Continuous b) (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    Continuous (adjust b x e) := by
  have h := (hb.comp (ct x e)).div
    (continuous_sqrt.comp ((continuous_const (y:=(1:ℝ))).sub (cv x e)))
    (fun u => (pos he hx hu u).ne')
  exact (continuous_const.add (cq e)).mul h

theorem split (hb : Continuous b) (he : |e| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    turn (frac b) x e = advance x e + x*avg (adjust b x e) := by
  unfold turn advance
  rw [← Orbit.mul, ← Orbit.add (cb he hx hu) (continuous_const.mul (cadj hb he hx hu))]
  congr 1
  funext u
  change (1+t x e u * b (t x e u))/√(1-v x e u)-1 =
    1/√(1-v x e u)-1 + x*((1+q e u)*(b (t x e u)/√(1-v x e u)))
  rw [show t x e u = x*(1+q e u) from rfl]
  ring

theorem kernel_zero (b : ℝ → ℝ) : kernel b (0,0) = b 0 := by simp [kernel]

theorem kernel_cont (hb : Continuous b) : ContinuousAt (kernel b) (0,0) := by
  exact (hb.comp continuous_fst).continuousAt.div
    (continuous_sqrt.comp ((continuous_const (y:=(1:ℝ))).sub continuous_snd)).continuousAt
    (by simp)

theorem close (he : |e| ≤ 1) (hx : 0 ≤ x) (u : ℝ) :
    dist (t x e u,v x e u) ((0,0) : ℝ × ℝ) ≤ 8*x := by
  obtain ⟨a,c⟩ := abs_le.mp (small he u)
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff, abs_le, t, v]
  constructor <;> constructor <;> nlinarith

theorem approx (hb : Continuous b) (he : |e| ≤ 1) :
    Tendsto (fun x => avg (adjust b x e)) (𝓝[>] (0:ℝ)) (𝓝 (b 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hk⟩ := Metric.continuousAt_iff.mp (kernel_cont hb) (ε/4) (by positivity)
  refine ⟨min (1/16) (δ/8), by positivity, ?_⟩
  intro x hx h
  change 0 < x at hx
  rw [Real.dist_eq,sub_zero,abs_of_pos hx,lt_min_iff] at h
  let g := fun u => b 0*(1+q e u)
  have cg : Continuous g := continuous_const.mul (continuous_const.add (cq e))
  have mg : avg g = b 0 := by
    unfold g
    rw [Orbit.mul, Orbit.add continuous_const (cq e), constant,(moments e).1,add_zero,mul_one]
  have hdiff : ∀ u, -(ε/2) ≤ adjust b x e u - g u ∧ adjust b x e u - g u ≤ ε/2 := by
    intro u
    have hh := hk (lt_of_le_of_lt (close he hx.le u) (by linarith [h.2]))
    rw [kernel_zero,Real.dist_eq] at hh
    rw [← abs_le]
    change |(1+q e u)*kernel b (t x e u,v x e u) - b 0*(1+q e u)| ≤ ε/2
    rw [mul_comm (b 0), ← mul_sub, abs_mul]
    have hq : |1+q e u| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (small he u)).1,(abs_le.mp (small he u)).2]
    exact le_trans (mul_le_mul hq hh.le (abs_nonneg _) (by norm_num)) (by linarith)
  have cf := cadj hb he hx.le h.1.le
  have hmean := bounds (cf.sub cg) hdiff
  rw [Orbit.sub cf cg, mg] at hmean
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hmean.1,hmean.2]

theorem transfer (hb : Continuous b) (he : |e| ≤ 1) :
    Tendsto (fun x => turn (frac b) x e / x) (𝓝[>] (0:ℝ)) (𝓝 (3+b 0)) := by
  refine ((coefficients he).1.add (approx hb he)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num))] with x hx hu
  change 0 < x at hx
  change x < 1/16 at hu
  rw [split hb he hx.le hu.le,add_div,mul_div_cancel_left₀ _ hx.ne']

end
end R2D210.Profile
