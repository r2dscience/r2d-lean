import R2D210.Profile

/-! # Recovering the radial comparison from nearly circular returns -/
namespace R2D210.Inverse
open Real Filter Topology R2D210.Orbit R2D210.Profile
noncomputable section
set_option autoImplicit false

def density (C : ℝ → ℝ) (x r : ℝ) := C (x*(1+r)) / √(1-(6+2*r)*x) - 1

variable {C D : ℝ → ℝ} {x : ℝ}

theorem at_zero (h : 0 < 1-6*x) (hc : Continuous C) :
    ContinuousAt (density C x) 0 := by
  unfold density
  have h1 : Continuous (fun r : ℝ => C (x*(1+r))) :=
    hc.comp (continuous_const.mul (continuous_const.add continuous_id'))
  have h2 : Continuous (fun r : ℝ => √(1-(6+2*r)*x)) :=
    continuous_sqrt.comp (continuous_const.sub
      ((continuous_const.add (continuous_const.mul continuous_id')).mul continuous_const))
  exact (h1.continuousAt.div h2.continuousAt
    (by simpa using (Real.sqrt_pos_of_pos h).ne')).sub continuousAt_const

theorem circular (h : 0 < 1-6*x) (hc : Continuous C) :
    Tendsto (fun e => turn C x e) (𝓝[>] (0:ℝ)) (𝓝 (C x / √(1-6*x) - 1)) := by
  have hzero : density C x 0 = C x / √(1-6*x) - 1 := by simp [density]
  rw [← hzero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (at_zero h hc) (ε/2) (half_pos hε)
  have hr : ContinuousAt (fun r : ℝ => 1-(6+2*r)*x) 0 :=
    (continuous_const.sub
      ((continuous_const.add (continuous_const.mul continuous_id')).mul continuous_const)).continuousAt
  obtain ⟨η,hη,hm⟩ := Metric.continuousAt_iff.mp hr (1-6*x) h
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro e he hd
  rw [Real.dist_eq, sub_zero, lt_min_iff] at hd
  have hq (u : ℝ) : dist (q e u) 0 ≤ |e| := by
    rw [Real.dist_eq,sub_zero,q,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hp (u : ℝ) : 0 < 1-v x e u := by
    have ht := hm ((hq u).trans_lt hd.2)
    rw [Real.dist_eq, abs_lt] at ht
    unfold v
    linarith [ht.1]
  have c : Continuous (fun u => density C x (q e u)) := by
    have z := (hc.comp (ct x e)).div
      (continuous_sqrt.comp ((continuous_const (y:=(1:ℝ))).sub (cv x e)))
      (fun u => (sqrt_pos_of_pos (hp u)).ne')
    exact z.sub continuous_const
  have bd := bounds (a:=density C x 0 - ε/2) (b:=density C x 0 + ε/2) c (by
    intro u
    have hu := hh ((hq u).trans_lt hd.1)
    rw [Real.dist_eq, abs_lt] at hu
    constructor <;> linarith [hu.1,hu.2])
  change dist (avg (fun u => density C x (q e u))) (density C x 0) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [bd.1,bd.2]

theorem recover (h : 0 < 1-6*x) (hc : Continuous C) {k : ℝ}
    (hk : Tendsto (fun e => turn C x e) (𝓝[>] (0:ℝ)) (𝓝 (k-1))) :
    C x = k * √(1-6*x) := by
  have hh := tendsto_nhds_unique (circular h hc) hk
  exact (div_eq_iff (sqrt_pos_of_pos h).ne').mp (by linarith)

theorem unique (h : 0 < 1-6*x) (hc : Continuous C) (hd : Continuous D)
    (same : ∀ᶠ e in 𝓝[>] (0:ℝ), turn C x e = turn D x e) : C x = D x := by
  have ht := (circular h hd).congr' (Filter.EventuallyEq.symm same)
  exact (recover h hc ht).trans (div_mul_cancel₀ _ (sqrt_pos_of_pos h).ne')

end
end R2D210.Inverse
