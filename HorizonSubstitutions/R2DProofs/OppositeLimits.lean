import R2DProofs.ThreeLevels
import R2DProofs.MetricRead

/-!
# Opposite relative limits on the same finite comparisons

The positive integer n labels different finite comparisons. None requires
an infinite hierarchy of realized boundaries. The quantities computed here
are part of the mathematical description. Observability of a separate
imbalance would be an extra reference, and is tested below.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.OppositeLimits
open R2D.Proofs.ThreeLevels R2D.Proofs.PairIntervals Filter R2D.PartI

/-- Both readings start at the middle observer, as in Addendum 185.
Move down by the reciprocal of the upward recurrence ratio. -/
def innerH (u : ℝ) (q : Bool) (n : ℕ) :=
  Readings.imbalance u (interval u q) 1 (fun _ => (innerRatio n)⁻¹)
def outerH (u : ℝ) (g : Bool) (n : ℕ) :=
  Readings.imbalance u u 1 (fun _ => outerRatio n g)

variable {u : ℝ} {n : ℕ}
theorem inner_formula (hu : 0 < u) (hn : 0 < n) (q : Bool) :
    innerH u q n = Real.log (gap q) - Real.log n := by
  have gp := gap_pos q
  have hp : 0 < u * (gap q : ℝ) := mul_pos hu gp
  simp [innerH,Readings.imbalance,abs_of_pos hu,abs_of_pos hp,inner_eq hn,
    interval,mul_div_cancel_left₀ _ hu.ne']

theorem outer_formula (hu : 0 < u) (hn : 0 < n) (g : Bool) :
    outerH u g n = Real.log (constraint n g) := by
  simp [outerH, Readings.imbalance, hu.ne',outer_eq hn]

/-- The end-to-end log comparison is the difference of the two
fixed-origin imbalances. It is independent of the selected pair. -/
theorem common_span (hu : 0 < u) (hn : 0 < n) (q : Bool) :
    outerH u q n - innerH u q n = Real.log ((n:ℝ)^2) := by
  rw [inner_formula hu hn,outer_formula hu hn,constraint,
      Real.log_mul (gap_pos q).ne' (show (n:ℝ) ≠ 0 by positivity),Real.log_pow]
  push_cast
  ring

theorem trials {b : ℕ} (hb : 0 < b) (large : 4*b < n) (q g : Bool) :
    MetricRead.OnlyFirst b n (gap q) ∧ MetricRead.OnlyFirst b (gap g*n) 1 := by
  have h : 0 < n := by omega
  have gq : 0 < gap q := by cases q <;> simp [gap_false,gap_true]
  have gg : 0 < gap g := by cases g <;> simp [gap_false,gap_true]
  rw [MetricRead.first_iff h gq hb,MetricRead.first_iff (Nat.mul_pos gg h) one_pos hb]
  cases q <;> cases g <;> simp [gap_false,gap_true] <;> omega

theorem grows (q : Bool) : Tendsto (fun n => Real.log (constraint n q)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (gap_pos q))

theorem opposite (hu : 0 < u) (q g : Bool) :
    Tendsto (innerH u q) atTop atBot ∧ Tendsto (outerH u g) atTop atTop := by
  constructor
  · apply tendsto_atBot.2
    intro z
    have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine ((eventually_gt_atTop 0).and (h.eventually (eventually_ge_atTop
      (Real.log (gap q) - z)))).mono ?_
    intro n hn
    rw [inner_formula hu hn.1]
    exact sub_le_comm.mp hn.2
  · apply (grows g).congr'
    exact (eventually_gt_atTop 0).mono fun _ hn => (outer_formula hu hn g).symm

theorem hidden_side (hu : 0 < u) (hn : 0 < n) :
    innerH u false n ≠ innerH u true n ∧ outerH u false n ≠ outerH u true n := by
  have h : Real.log (constraint n false) < Real.log (constraint n true) := by
    apply Real.log_lt_log
    · have := gap_pos false
      unfold constraint
      positivity
    · apply mul_lt_mul_of_pos_right _ (by positivity : (0:ℝ) < n)
      norm_num [gap_false,gap_true]
  rw [inner_formula hu hn, inner_formula hu hn, outer_formula hu hn, outer_formula hu hn]
  have sep : Real.log (gap false) < Real.log (gap true) :=
    Real.log_lt_log (gap_pos false) (by norm_num [gap_false,gap_true])
  exact ⟨(sub_lt_sub_right sep (Real.log n)).ne,h.ne⟩

/-- Under the same reference, either separate imbalance resolves both
branch indices of the matched menu. -/
theorem distinguish_both (hu : 0 < u) (hn : 0 < n) :
    Function.Injective (fun q => innerH u q n) ∧ Function.Injective (fun q => outerH u q n) := by
  obtain ⟨h,k⟩ := hidden_side hu hn
  have inj : ∀ f : Bool → ℝ, f false ≠ f true → Function.Injective f := by
    intro f hne a b e
    cases a <;> cases b
    · rfl
    · exact (hne e).elim
    · exact (hne e.symm).elim
    · rfl
  exact ⟨inj _ h,inj _ k⟩

end R2D.Proofs.OppositeLimits
