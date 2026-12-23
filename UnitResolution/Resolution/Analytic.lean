import R2D187.Records
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From the two large-record estimates to shrinking

The geometric inputs are the disk conclusion of Jaswal's Theorem 1.2
and the diameter conclusion of Theorem 1.3, together with the bound 2 on
the parent conformal radius. We formalize the final argument in §22.2,
p. 132, for nests starting at the full locus. No estimate about satellite
geometry is postulated as an axiom. Positions start at zero, so the
second attachment has index 1 and selects the cell at depth 2.
-/

namespace Resolution.Analytic

open R2D187 Filter Topology Metric

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X)
variable {θ C : ℝ} {p₀ : ℕ}

/-- Absolute value of the turn represented in the interval (−1/2, 1/2]. -/
noncomputable def turnSize {p : ℕ} (r : Rotation p) : ℝ :=
  (min r.val.val (p - r.val.val) : ℕ) / (p : ℝ)

/-- The sibling's denominator, with the exponent θ/2 inside the floor. -/
noncomputable def siblingDenom (θ : ℝ) (p : ℕ) : ℕ := ⌊(p : ℝ) ^ (θ/2)⌋₊

/-- Only bounds on the conformal radius s are needed. The disk center
may be any point, since only distances within the disk enter the proof. -/
def JaswalBounds (θ C : ℝ) (p₀ : ℕ) : Prop :=
  0 < θ ∧ 0 ≤ C ∧
  ∀ (a : Address q) (j : ℕ), 0 < j → p₀ ≤ q j → (∀ i < j, q i < q j) →
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 2 ∧
      (((q (j-1) : ℝ) < (q j : ℝ) ^ θ ∨ turnSize (a j) > (q j : ℝ) ^ (-θ)) →
        ∃ z : X, N.cell a (j+1) ⊆ closedBall z ((q j : ℝ) ^ (-(1/5 : ℝ)) * s)) ∧
      (((q j : ℝ) ^ θ ≤ (q (j-1) : ℝ) ∧ turnSize (a j) ≤ (q j : ℝ) ^ (-θ)) →
        diam (N.cell a (j+1)) ≤ C * s / (siblingDenom θ (q j) : ℝ))

/-- Twice the radius with s ≤ 2 gives the first diameter majorant. -/
theorem disk_bound {A : Set X} {z : X} {p : ℕ} {s : ℝ} (hs : s ≤ 2)
    (inside : A ⊆ closedBall z ((p : ℝ) ^ (-(1/5 : ℝ)) * s)) :
    diam A ≤ 4 * (p : ℝ) ^ (-(1/5 : ℝ)) := by
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p) (-(1/5 : ℝ))
  apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) hp)
  intro x hx y hy
  have d := (dist_triangle_right x y z).trans
    (add_le_add (mem_closedBall.mp (inside hx)) (mem_closedBall.mp (inside hy)))
  linarith [mul_le_mul_of_nonneg_left hs hp]

theorem disk_decay :
    Tendsto (fun p : ℕ => 4 * (p : ℝ) ^ (-(1/5 : ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ => (p : ℝ) ^ (-(1/5 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop
  simpa using h.const_mul 4

theorem sibling_growth (hθ : 0 < θ) : Tendsto (siblingDenom θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (half_pos hθ)).comp tendsto_natCast_atTop_atTop)

theorem pinning_decay (hθ : 0 < θ) (C : ℝ) :
    Tendsto (fun p : ℕ => C * 2 / (siblingDenom θ p : ℝ)) atTop (𝓝 0) := by
  have growth : Tendsto (fun p : ℕ => (siblingDenom θ p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sibling_growth hθ)
  exact growth.const_div_atTop _

/-- A single threshold works for every branch. The maximum with q 0
excludes the first attachment, where no preceding denominator exists. -/
theorem uniform_record_estimate (h : JaswalBounds N θ C p₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (a : Address q) (j : ℕ), B < q j → (∀ i < j, q i < q j) →
      diam (N.cell a (j+1)) < ε := by
  obtain ⟨hθ, hC, estimates⟩ := h
  obtain ⟨u, hu⟩ := eventually_atTop.mp (disk_decay.eventually (gt_mem_nhds hε))
  obtain ⟨v, hv⟩ := eventually_atTop.mp ((pinning_decay hθ C).eventually (gt_mem_nhds hε))
  refine ⟨max (max p₀ (q 0)) (max u v), ?_⟩
  intro a j hj recd
  have positive : 0 < j := by
    by_contra! eq
    have e : j = 0 := by omega
    subst j
    omega
  obtain ⟨s, _, hs, disk, pin⟩ := estimates a j positive (by omega) recd
  by_cases first : (q (j-1) : ℝ) < (q j : ℝ) ^ θ ∨ turnSize (a j) > (q j : ℝ) ^ (-θ)
  · obtain ⟨z, inside⟩ := disk first
    exact lt_of_le_of_lt (disk_bound hs inside) (hu (q j) (by omega))
  · push_neg at first
    exact lt_of_le_of_lt ((pin first).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hC) (Nat.cast_nonneg _))) (hv (q j) (by omega))

theorem record_estimate (h : JaswalBounds N θ C p₀) : RecordEstimate N := by
  intro a ε hε
  obtain ⟨B, bound⟩ := uniform_record_estimate N h ε hε
  exact ⟨B, bound a⟩

theorem shrinks (hu : ∀ m, ∃ i, m < q i) (h : JaswalBounds N θ C p₀) : N.Shrinks :=
  shrinks_of_records N hu (record_estimate N h)

end Resolution.Analytic
