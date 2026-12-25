import R2D210.Profile
import R2D210.Dyadic

/-! # From two completion counts to the angular excess

A continuous extension of C off the physical interval is convenient.
The limit uses only positive t near zero. E(s)=4πs f(s), and a fourfold
increase in s halves t. This comparison cancels the unit on f.
-/
namespace R2D210.Bridge
open Real Filter Topology R2D210.Orbit R2D210.Profile R2D210.Dyadic
noncomputable section
set_option autoImplicit false

variable {C : ℝ → ℝ} {b e x : ℝ}

theorem shells {s k h : ℝ} (hs : 0 < s) (hk : 0 < k) (hh : C h ≠ 0) :
    (4*π*(4*s)*(k*C (h/2))) / (4*(4*π*s*(k*C h))) = C (h/2)/C h := by
  field_simp
  ring

def ext (C : ℝ → ℝ) (b t : ℝ) := if 0 < t then Dyadic.slope C t else b

theorem origin (C : ℝ → ℝ) (b : ℝ) : ext C b 0 = b := by simp [ext]

theorem extend (hc : Continuous C)
    (h : Tendsto (Dyadic.slope C) (𝓝[>] (0:ℝ)) (𝓝 b)) : Continuous (ext C b) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy|hy|hy
  · apply (continuousAt_const (y:=b)).congr
    filter_upwards [gt_mem_nhds hy] with t ht
    simp [ext, not_lt.mpr (le_of_lt ht)]
  · subst y
    rw [Metric.continuousAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at h
    intro ε hε
    obtain ⟨δ,hd,hh⟩ := h ε hε
    refine ⟨δ,hd,?_⟩
    intro x hx
    by_cases hpos : 0 < x
    · simpa [ext,hpos] using hh (x:=x) hpos hx
    · simpa [ext,hpos] using hε
  · have hd : ContinuousAt (Dyadic.slope C) y :=
      (hc.continuousAt.sub continuousAt_const).div continuousAt_id hy.ne'
    apply hd.congr
    filter_upwards [lt_mem_nhds hy] with t ht
    simp [ext, show 0 < t from ht]

theorem restore (hc : C 0 = 1) (b : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    frac (ext C b) z = C z := by
  rcases hz.eq_or_lt with h|h
  · subst z
    simp [frac,hc]
  · simp only [frac, ext, if_pos h, Dyadic.slope]
    field_simp

theorem same_reading (hc : C 0 = 1) (b : ℝ) (he : |e| ≤ 1) (hx : 0 ≤ x) :
    turn (frac (ext C b)) x e = turn C x e := by
  unfold turn
  congr 1
  funext u
  have ht : 0 ≤ t x e u := mul_nonneg hx (by linarith [(abs_le.mp (small he u)).1])
  rw [restore hc b ht]

/-- The two-shell limit, the orientation being measured against one reference. -/
theorem count_to_angle (hc : Continuous C) (h0 : C 0 = 1) (he : |e| ≤ 1)
    (h : Tendsto (test C) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun x => turn C x e / x) (𝓝[>] (0:ℝ)) (𝓝 (3+b)) := by
  have hlim : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [← h0]
    exact hc.continuousAt.continuousWithinAt
  have H := Profile.transfer (extend hc ((Dyadic.transfer hlim).mp h)) he
  rw [origin] at H
  exact H.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [same_reading h0 b he (le_of_lt (show 0 < x from hx))])

theorem three_iff (hc : Continuous C) (h0 : C 0 = 1) (he : |e| ≤ 1)
    (h : Tendsto (test C) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun x => turn C x e / x) (𝓝[>] (0:ℝ)) (𝓝 3) ↔ b = 0 := by
  have h₁ := count_to_angle hc h0 he h
  constructor
  · intro h₂
    linarith [tendsto_nhds_unique h₁ h₂]
  · intro hb
    simpa [hb] using h₁

end
end R2D210.Bridge
