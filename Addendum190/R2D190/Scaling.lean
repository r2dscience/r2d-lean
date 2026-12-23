import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From finite comparisons to real scale changes

The natural-number law must hold for every positive multiplier at every
starting scale. Reflection gives negative multipliers. Clearing denominators
gives rational multipliers. Continuity is used only for the last extension.
-/

namespace R2D190.Scaling

/-- The family of integer dilations supplied by the finite comparisons. -/
def NatLaw (h : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ t : ℝ, h ((n : ℝ) * t) = (n : ℝ) ^ 2 * h t

variable {h : ℝ → ℝ}

theorem at_zero (hs : NatLaw h) : h 0 = 0 := by
  have e := hs 2 (by decide) 0
  norm_num at e
  linarith

theorem nat_scale (hs : NatLaw h) (n : ℕ) (t : ℝ) :
    h ((n : ℝ) * t) = (n : ℝ) ^ 2 * h t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [at_zero hs]
  · exact hs n hn t

theorem int_scale (he : ∀ t, h (-t) = h t) (hs : NatLaw h) (z : ℤ) (t : ℝ) :
    h ((z : ℝ) * t) = (z : ℝ) ^ 2 * h t := by
  cases z with
  | ofNat n => exact_mod_cast nat_scale hs n t
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, he, neg_sq]
    exact nat_scale hs (n + 1) t

theorem rat_scale (he : ∀ t, h (-t) = h t) (hs : NatLaw h) (q : ℚ) (t : ℝ) :
    h ((q : ℝ) * t) = (q : ℝ) ^ 2 * h t := by
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have e : (q.den : ℝ) * q = (q.num : ℝ) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hd.ne']
  apply mul_left_cancel₀ (sq_pos_of_pos hd).ne'
  rw [← hs q.den q.den_pos, ← mul_assoc, e, int_scale he hs,
    ← mul_assoc, ← mul_pow, e]

/-- Extend the count comparison to a real multiplier by density. -/
theorem real_scale (hc : Continuous h) (he : ∀ t, h (-t) = h t) (hs : NatLaw h)
    (a t : ℝ) : h (a * t) = a ^ 2 * h t := by
  have e : (fun x : ℝ => h (x * t)) = fun x : ℝ => x ^ 2 * h t := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      (hc.comp (continuous_id.mul continuous_const))
      ((continuous_id.pow 2).mul continuous_const)
    exact funext fun q => rat_scale he hs q t
  exact congrFun e a

theorem quadratic (hc : Continuous h) (he : ∀ t, h (-t) = h t) (hs : NatLaw h)
    (t : ℝ) : h t = t ^ 2 * h 1 := by
  simpa using real_scale hc he hs t 1

theorem square_law (c : ℝ) : NatLaw (fun t => t ^ 2 * c) := by
  intro n _ t
  dsimp only
  rw [mul_pow, mul_assoc]

theorem quadratic_iff (hc : Continuous h) (he : ∀ t, h (-t) = h t) :
    NatLaw h ↔ ∀ t : ℝ, h t = t ^ 2 * h 1 := by
  refine ⟨fun hs => quadratic hc he hs, fun e n _ t => ?_⟩
  rw [e ((n : ℝ) * t), e t, mul_pow, mul_assoc]

/-- Changing the score unit and the starting unit preserves every finite test. -/
theorem rescale (hs : NatLaw h) (c u : ℝ) : NatLaw (fun t => c * h (t * u)) := by
  intro n hn t
  dsimp only
  rw [mul_assoc (n : ℝ) t u, hs n hn]
  ring

end R2D190.Scaling
