import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two crossings and a common clock

The radial mark is measured from perihelion. The real function F is a
density per radial mark expressed as a function of q = e cos χ. Continuity
is needed only after substitution, so F may have poles outside the band.
The parameter a is the λ of the manuscript.
-/

namespace R2D212.Clock
open Real intervalIntegral
noncomputable section
set_option autoImplicit false

def along (e : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := F (e * cos t)

def elapsed (e : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, along e F u

def perturb (w : ℝ → ℝ) (q : ℝ) : ℝ := (q - q ^ 3) * w q

/-- The baseline F is the product of the reference angular rate and w. -/
def profile (F w : ℝ → ℝ) (x a q : ℝ) : ℝ :=
  F q + (a * x) * perturb w q

theorem profile_factor (D w : ℝ → ℝ) (x a q : ℝ) :
    profile (fun s => D s * w s) w x a q =
      (D q + a * x * (q - q ^ 3)) * w q := by
  unfold profile perturb
  ring

theorem reflected_mark (e : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    along e F (2 * π - t) = along e F t := by
  simp only [along, cos_two_pi_sub]

theorem opposite_mark (e : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    along e F (π - t) = F (-(e * cos t)) := by
  simp only [along, cos_pi_sub, mul_neg]

variable {e : ℝ} {F w : ℝ → ℝ}

/-- The part of a cycle after the reflected mark takes as long as
the part before the original mark. -/
theorem reflected_elapsed (hF : Continuous (along e F)) (t : ℝ) :
    elapsed e F (2 * π - t) + elapsed e F t = elapsed e F (2 * π) := by
  have h : elapsed e F t = ∫ u in (2 * π - t)..(2 * π), along e F u := by
    simpa only [reflected_mark, sub_zero, elapsed] using
      (integral_comp_sub_left (a := 0) (b := t) (along e F) (2 * π))
  rw [h]
  exact integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)

theorem period_twice (hF : Continuous (along e F)) :
    elapsed e F (2 * π) = 2 * elapsed e F π := by
  have h := reflected_elapsed hF π
  rw [show 2 * π - π = π by ring] at h
  exact h.symm.trans (two_mul _).symm

/-- In the outward half, adding the rates at opposite q gives the
integrand for one quarter. -/
theorem half_pair (hF : Continuous (along e F)) :
    elapsed e F π =
      ∫ t in (0 : ℝ)..π / 2, along e F t + F (-(e * cos t)) := by
  have hr : Continuous (fun t => along e F (π - t)) :=
    hF.comp (continuous_const.sub continuous_id)
  have h := integral_comp_sub_left (a := 0) (b := π / 2) (along e F) π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
  simp only [← opposite_mark]
  rw [integral_add (hF.intervalIntegrable _ _) (hr.intervalIntegrable _ _), h]
  exact (integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)).symm

theorem perturb_pair (w : ℝ → ℝ) (q : ℝ) :
    perturb w q + perturb w (-q) = (q - q ^ 3) * (w q - w (-q)) := by
  unfold perturb
  ring

def outwardCoefficient (x e : ℝ) (w : ℝ → ℝ) : ℝ :=
  x * elapsed e (perturb w) (π / 2)

def periodCoefficient (x e : ℝ) (w : ℝ → ℝ) : ℝ :=
  2 * x * ∫ u in (0 : ℝ)..π / 2,
    (e * cos u - (e * cos u) ^ 3) * (w (e * cos u) - w (-(e * cos u)))

theorem period_pair (hw : Continuous (along e (perturb w))) (x : ℝ) :
    x * elapsed e (perturb w) (2 * π) = periodCoefficient x e w := by
  rw [period_twice hw, half_pair hw]
  simp only [along, perturb_pair, periodCoefficient]
  ring

theorem profile_continuous (hF : Continuous (along e F))
    (hw : Continuous (along e (perturb w))) (x a : ℝ) :
    Continuous (along e (profile F w x a)) :=
  hF.add (continuous_const.mul hw)

theorem elapsed_affine (hF : Continuous (along e F))
    (hw : Continuous (along e (perturb w))) (x a t : ℝ) :
    elapsed e (profile F w x a) t =
      elapsed e F t + a * (x * elapsed e (perturb w) t) := by
  have hc : Continuous (fun u => a * x * along e (perturb w) u) :=
    continuous_const.mul hw
  change (∫ u in (0 : ℝ)..t, along e F u + a * x * along e (perturb w) u) = _
  rw [integral_add (hF.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_const_mul, mul_assoc]
  rfl

/-- Theorem 212.4. Both shifts follow from integration of the same profile. -/
theorem two_shifts (hF : Continuous (along e F))
    (hw : Continuous (along e (perturb w))) (x a : ℝ) :
    elapsed e (profile F w x a) (π / 2) =
      elapsed e F (π / 2) + a * outwardCoefficient x e w ∧
    elapsed e (profile F w x a) (2 * π) =
      elapsed e F (2 * π) + a * periodCoefficient x e w := by
  exact ⟨elapsed_affine hF hw x a _, by
    rw [elapsed_affine hF hw, period_pair hw]⟩

theorem opposite_changes {A B a : ℝ} (u T : ℝ)
    (hA : 0 < A) (hB : B < 0) (ha : 0 < a) :
    u < u + a * A ∧ T + a * B < T :=
  ⟨lt_add_of_pos_right _ (mul_pos ha hA),
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ha hB)⟩

/-- The arbitrary perihelion epoch cancels when crossing readings are subtracted. -/
theorem passage_interval (hF : Continuous (along e F)) (epoch : ℝ) :
    (epoch + elapsed e F (3 * π / 2)) - (epoch + elapsed e F (π / 2)) =
      elapsed e F (2 * π) - 2 * elapsed e F (π / 2) := by
  have h := reflected_elapsed hF (π / 2)
  rw [show 2 * π - π / 2 = 3 * π / 2 by ring] at h
  linarith only [h]

def contrast (f T tOut tIn : ℝ) : ℝ := (tIn - tOut) - (1 - 2 * f) * T

theorem contrast_shift {u T : ℝ} (hT : T ≠ 0) (A B a : ℝ) :
    ((T + a * B) - 2 * (u + a * A)) - (1 - 2 * (u / T)) * (T + a * B) =
      2 * a * (u / T * B - A) := by
  have h : u / T * T = u := div_mul_cancel₀ _ hT
  linear_combination 2 * h

/-- Theorem 212.5, with the orbit, measured crossing epochs and period explicit. -/
theorem two_crossings (hF : Continuous (along e F))
    (hw : Continuous (along e (perturb w))) (hT : elapsed e F (2 * π) ≠ 0)
    (x a epoch : ℝ) :
    let f := elapsed e F (π / 2) / elapsed e F (2 * π)
    let t := elapsed e (profile F w x a)
    contrast f (t (2 * π)) (epoch + t (π / 2)) (epoch + t (3 * π / 2)) =
      2 * a * (f * periodCoefficient x e w - outwardCoefficient x e w) := by
  dsimp only [contrast]
  obtain ⟨ho, hp⟩ := two_shifts hF hw x a
  rw [passage_interval (profile_continuous hF hw x a), hp, ho]
  exact contrast_shift hT _ _ _

theorem contrast_negative {f A B : ℝ} (hf : 0 < f) (hA : 0 < A) (hB : B < 0) :
    2 * (f * B - A) < 0 := by
  have h := mul_neg_of_pos_of_neg hf hB
  linarith only [h, hA]

theorem recover_parameter {f A B : ℝ} (hf : 0 < f) (hA : 0 < A) (hB : B < 0)
    {a d : ℝ} (hd : d = 2 * a * (f * B - A)) : d / (2 * (f * B - A)) = a := by
  apply (div_eq_iff (ne_of_lt (contrast_negative hf hA hB))).mpr
  rw [hd]
  ring

theorem contrast_injective {f A B : ℝ} (hf : 0 < f) (hA : 0 < A) (hB : B < 0) :
    Function.Injective (fun a : ℝ => 2 * a * (f * B - A)) := by
  intro a b h
  exact (recover_parameter hf hA hB (a := a) rfl).symm.trans
    (recover_parameter hf hA hB (a := b) h)

end
end R2D212.Clock
