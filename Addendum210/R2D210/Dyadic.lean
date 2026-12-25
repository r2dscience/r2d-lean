import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a two-shell count ratio to the slope of the completion fraction

The outer shell has twice the areal radius, hence half the compactness t.
Only the limit of the completion fraction at zero from the right is assumed.
The value assigned at zero itself is irrelevant.
-/
namespace R2D210.Dyadic
open Filter Topology
noncomputable section
set_option autoImplicit false

def test (C : ℝ → ℝ) (t : ℝ) := 2*(1-C (t/2)/C t)/t
def slope (C : ℝ → ℝ) (t : ℝ) := (C t-1)/t
def change (C : ℝ → ℝ) (t : ℝ) := 2*(C t-C (t/2))/t

theorem ratio {C : ℝ → ℝ} {t : ℝ} (hc : C t ≠ 0) :
    test C t * C t = change C t := by
  unfold test change
  rw [div_mul_eq_mul_div, mul_assoc, sub_mul, div_mul_cancel₀ _ hc, one_mul]

theorem difference (C : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    change C t = 2*slope C t - slope C (t/2) := by
  unfold slope change
  field_simp
  ring

theorem half :
    Tendsto (fun t : ℝ => t / 2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h.div_const 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (show (0:ℝ) < t from ht)

theorem halves {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => t / (2:ℝ)^n) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop t
  · exact Eventually.of_forall fun _ => show 0 < t / _ by positivity

/-- A bound on each successive comparison controls the whole remaining
difference from the far-shell value, with the same coefficient. -/
theorem cascade {g : ℝ → ℝ} {t B : ℝ} (ht : 0 < t)
    (hl : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0))
    (he : ∀ u : ℝ, 0 < u → u ≤ t → |g u-g (u/2)| ≤ B*u/2) :
    |g t| ≤ B*t := by
  let z := fun u => |g u|-B*u
  have hz : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [z] using hl.abs.sub (h.const_mul B)
  have step (u : ℝ) (h : 0 < u) (hu : u ≤ t) : z u ≤ z (u/2) := by
    have hh := abs_add_le (g u-g (u/2)) (g (u/2))
    rw [sub_add_cancel] at hh
    unfold z
    linarith [he u h hu]
  have chain (n : ℕ) : t / 2^n ≤ t ∧ z t ≤ z (t / 2^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← div_div]
      have hp : 0 < t / 2^n := by positivity
      exact ⟨le_trans (half_lt_self hp).le ih.1,ih.2.trans (step _ hp ih.1)⟩
  have h0 : z t ≤ 0 :=
    ge_of_tendsto (hz.comp (halves ht)) (Eventually.of_forall fun n => (chain n).2)
  exact sub_nonpos.mp h0

theorem threshold {C : ℝ → ℝ} {t B b : ℝ} (ht : 0 < t)
    (hc : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 1))
    (he : ∀ u : ℝ, 0 < u → u ≤ t → |change C u-b| ≤ B) :
    |slope C t-b| ≤ B := by
  let g := fun u => C u-1-b*u
  have hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa [g] using (hc.sub_const 1).sub (h.const_mul b)
  have hd : ∀ u : ℝ, 0 < u → u ≤ t → |g u-g (u/2)| ≤ B*u/2 := by
    intro u hu hut
    have hid : g u-g (u/2) = (change C u-b)*(u/2) := by
      unfold g change
      field_simp
      ring
    rw [hid,abs_mul,abs_of_pos (half_pos hu),mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (he u hu hut) (half_pos hu).le
  have heq : slope C t-b = g t/t := by
    unfold slope g
    field_simp
    ring
  rw [heq,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact cascade ht hg hd

theorem change_iff {C : ℝ → ℝ} {b : ℝ}
    (hc : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (change C) (𝓝[>] (0:ℝ)) (𝓝 b) ↔
    Tendsto (slope C) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  constructor
  · intro h
    rw [Metric.tendsto_nhdsWithin_nhds] at h ⊢
    intro ε hε
    obtain ⟨δ,hδ,hu⟩ := h (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro t ht htd
    change 0 < t at ht
    rw [Real.dist_eq,sub_zero,abs_of_pos ht] at htd
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply threshold ht hc
    intro u hpos hut
    have huv : dist u 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hpos]
      exact hut.trans_lt htd
    simpa [Real.dist_eq] using (hu (x:=u) hpos huv).le
  · intro h
    have hh := (h.const_mul 2).sub (h.comp half)
    rw [show 2*b-b = b by ring] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (difference C ht).symm

theorem transfer {C : ℝ → ℝ} {b : ℝ} (hc : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (test C) (𝓝[>] (0:ℝ)) (𝓝 b) ↔
    Tendsto (slope C) (𝓝[>] (0:ℝ)) (𝓝 b) := by
  rw [← change_iff hc]
  have hn := hc.eventually (eventually_gt_nhds (by norm_num : (0:ℝ) < 1))
  constructor
  · intro h
    have hh := h.mul hc
    rw [mul_one] at hh
    exact hh.congr' (hn.mono fun _ ht => ratio ht.ne')
  · intro h
    have hh := h.div hc (by norm_num)
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [hn] with t ht
    exact (div_eq_iff ht.ne').mpr (ratio ht.ne').symm

end
end R2D210.Dyadic
