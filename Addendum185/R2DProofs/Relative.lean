import R2DProofs.Horizons

/-!
# Relative resolution and the two imbalance limits

A precision b permits every comparison at or above 1/b of the larger
separation. Equivalently, multiply both offsets by b and take the larger
unscaled separation as the least threshold. The result quantifies over
every fixed finite precision. It makes no assertion about which comparison
families are physically available at a particular observing boundary.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Relative
open Filter R2D.PartI R2D.PartI.Carry R2D.Proofs.Horizons

def contrast (D R : ℕ → ℕ) (n : ℕ) : ℝ := Real.log (D n) - Real.log (R n)
def instrument (D R : ℕ → ℕ) (b : ℕ) :=
  limitRead (fun n => b * D n) (fun n => b * R n) (fun n => max (D n) (R n))

variable (D R : ℕ → ℕ) (hd : ∀ n, 0 < D n) (hr : ∀ n, 0 < R n)
include hd hr

/-- Explicit link to the Part I imbalance on any common count domain
whose reference is 1 and whose endpoint totals are D and R. -/
theorem partI (n : ℕ) (ρ N : ℕ → ℝ) (hn : ∀ j ≤ n, 0 < N j)
    (h0 : N 0 = 1) (he : N n = R n)
    (hρ : ∀ j < n, ρ j = N (j+1) / N j) :
    Readings.imbalance 1 (D n) n ρ = contrast D R n := by
  have a : (0 : ℝ) < D n := by exact_mod_cast hd n
  have c : (0 : ℝ) < R n := by exact_mod_cast hr n
  rw [Readings.imbalance_common_domain n ρ N one_ne_zero a.ne' hn hρ, he, h0]
  simp [contrast, abs_of_pos a, abs_of_pos c]

theorem visibility_iff (b : ℕ) (hb : 0 < b) :
    (Determines (instrument D R b).label Prod.fst ↔ ∃ᶠ n in atTop, R n ≤ b * D n) ∧
    (Determines (instrument D R b).label Prod.snd ↔ ∃ᶠ n in atTop, D n ≤ b * R n) := by
  have h := limit_visibility (fun n => b * D n) (fun n => b * R n)
    (fun n => max (D n) (R n))
    (Eventually.of_forall fun n => lt_of_lt_of_le (lt_min (hd n) (hr n)) (min_le_max))
  have bound (x : ℕ) : x ≤ b * x := by simpa using Nat.mul_le_mul_right x hb
  simp only [instrument, h.1, h.2, max_le_iff, bound, true_and, and_true]

private theorem above (b n : ℕ) (hb : 0 < b) :
    Real.log (b : ℝ) < contrast D R n ↔ b * R n < D n := by
  have d : (0 : ℝ) < D n := by exact_mod_cast hd n
  have r : (0 : ℝ) < R n := by exact_mod_cast hr n
  have a : (0 : ℝ) < b := by exact_mod_cast hb
  rw [contrast, lt_sub_iff_add_lt, ← Real.log_mul a.ne' r.ne',
    Real.log_lt_log_iff (mul_pos a r) d]
  exact_mod_cast Iff.rfl

theorem growth :
    Tendsto (contrast D R) atTop atTop ↔
    ∀ b : ℕ, 0 < b → ∀ᶠ n in atTop, b * R n < D n := by
  constructor
  · intro h b hb
    exact (h.eventually (eventually_gt_atTop (Real.log b))).mono
      fun n e => (above D R hd hr b n hb).mp e
  · intro h
    apply tendsto_atTop.2
    intro z
    obtain ⟨b, hb⟩ := exists_nat_gt (Real.exp z)
    have a : (0 : ℝ) < b := (Real.exp_pos z).trans hb
    have bpos : 0 < b := by exact_mod_cast a
    exact (h b bpos).mono fun n e =>
      le_of_lt (((Real.lt_log_iff_exp_lt a).mpr hb).trans
        ((above D R hd hr b n bpos).mpr e))

private theorem high (b : ℕ) (hb : 0 < b) :
    (Determines (instrument D R b).label Prod.fst ∧
      ¬ Determines (instrument D R b).label Prod.snd) ↔
    ∀ᶠ n in atTop, b * R n < D n := by
  rw [(visibility_iff D R hd hr b hb).1, (visibility_iff D R hd hr b hb).2]
  simp only [Filter.Frequently, not_not, not_le]
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  intro f
  obtain ⟨n, a, c⟩ := (e.and f).exists
  have mul (x : ℕ) : x ≤ b * x := by simpa using Nat.mul_le_mul_right x hb
  exact (not_lt_of_ge ((mul _).trans (a.le.trans (mul _)))) c

/-- This is a necessary and sufficient condition, with no limit hypothesis
inside the recovery test on the right. -/
theorem gravitational_iff :
    Tendsto (contrast D R) atTop atTop ↔ ∀ b : ℕ, 0 < b →
      Determines (instrument D R b).label Prod.fst ∧
      ¬ Determines (instrument D R b).label Prod.snd := by
  rw [growth D R hd hr]
  exact forall_congr' fun b => forall_congr' fun hb => (high D R hd hr b hb).symm

theorem quantum_iff :
    Tendsto (contrast D R) atTop atBot ↔ ∀ b : ℕ, 0 < b →
      Determines (instrument D R b).label Prod.snd ∧
      ¬ Determines (instrument D R b).label Prod.fst := by
  have flip : Tendsto (contrast D R) atTop atBot ↔ Tendsto (contrast R D) atTop atTop := by
    constructor
    · intro h
      simpa [Function.comp_def, contrast, neg_sub] using tendsto_neg_atBot_atTop.comp h
    · intro h
      simpa [Function.comp_def, contrast, neg_sub] using tendsto_neg_atTop_atBot.comp h
  rw [flip, gravitational_iff R D hr hd]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  rw [(visibility_iff D R hd hr b hb).1, (visibility_iff D R hd hr b hb).2,
    (visibility_iff R D hr hd b hb).1, (visibility_iff R D hr hd b hb).2]

/-- If one finite budget covers both ratios eventually, both readings survive. -/
theorem bounded (b : ℕ) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, R n ≤ b * D n ∧ D n ≤ b * R n) :
    Function.Injective (instrument D R b).label := by
  have v := visibility_iff D R hd hr b hb
  have a := (determines_iff _ _).mp (v.1.mpr (h.mono (fun _ e => e.1)).frequently)
  have c := (determines_iff _ _).mp (v.2.mpr (h.mono (fun _ e => e.2)).frequently)
  exact fun x y e => Prod.ext (a x y e) (c x y e)

def jointStage (D R : ℕ → ℕ) (b n : ℕ) :=
  Function.Injective (tests (b * D n) (b * R n) (max (D n) (R n)))

theorem joint_stage_iff (b n : ℕ) (hb : 0 < b) :
    jointStage D R b n ↔ |contrast D R n| ≤ Real.log (b : ℝ) := by
  have a : 0 < max (D n) (R n) :=
    lt_of_lt_of_le (lt_min (hd n) (hr n)) min_le_max
  have bound (x : ℕ) : x ≤ b*x := by simpa using Nat.mul_le_mul_right x hb
  have flip : -contrast D R n = contrast R D n := neg_sub _ _
  rw [jointStage, thermal _ _ _ a, le_min_iff, max_le_iff, max_le_iff,
    and_iff_right (bound _), and_iff_left (bound _), abs_le, neg_le,
    flip, ← not_lt (b := contrast R D n), ← not_lt (b := contrast D R n)]
  simp only [above D R hd hr b n hb, above R D hr hd b n hb, not_lt]

/-- Joint resolution at every sufficiently late stage with *some fixed*
precision is equivalent to eventual boundedness of the absolute imbalance.
This is stronger than distinguishing a pair at arbitrarily late stages. -/
theorem thermal_iff :
    (∃ b : ℕ, 0 < b ∧ ∀ᶠ n in atTop, jointStage D R b n) ↔
    ∃ M : ℝ, ∀ᶠ n in atTop, |contrast D R n| ≤ M := by
  constructor
  · rintro ⟨b,hb,e⟩
    exact ⟨Real.log b, e.mono fun n h => (joint_stage_iff D R hd hr b n hb).mp h⟩
  · rintro ⟨M,e⟩
    obtain ⟨b,hb⟩ := exists_nat_gt (Real.exp M)
    have a : (0 : ℝ) < b := (Real.exp_pos M).trans hb
    have bp : 0 < b := by exact_mod_cast a
    exact ⟨b,bp,e.mono fun n h => (joint_stage_iff D R hd hr b n bp).mpr
      (h.trans ((Real.lt_log_iff_exp_lt a).mpr hb).le)⟩

end R2D.Proofs.Relative
