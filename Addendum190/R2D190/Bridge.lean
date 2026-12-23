import R2D190.Calibration
import R2D190.Extension
import Mathlib.Data.Real.Sqrt

/-! # Multiplicity, squared marks and physical units

The first two sections are count statements. The last is algebra conditional
on supplied physical equations. The variables G, c, L, p and w are real
numbers standing for G, c, the patch radius, π and ℏ, respectively.
-/
noncomputable section
namespace R2D190.Bridge
open Calibration Extension Pairs

theorem log_grid (m k : ℕ) :
    Real.log ((m^(k^2) : ℕ) : ℝ) = ((k : ℝ) * Real.sqrt (Real.log m))^2 := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, mul_pow,
      Real.sq_sqrt (Real.log_natCast_nonneg m)]

theorem exact_marks (m k : ℕ) :
    Real.sqrt (Real.log ((m^(k^2) : ℕ) : ℝ)) = (k:ℝ) * Real.sqrt (Real.log m) := by
  rw [log_grid, Real.sqrt_sq (by positivity)]

theorem double_mark (m : ℕ) :
    Real.sqrt (Real.log ((m^4 : ℕ) : ℝ)) = 2 * Real.sqrt (Real.log m) := by
  simpa using exact_marks m 2

theorem two_copies (f : ℕ → ℝ) (s : IsScore f) (m : ℕ) (hm : 0 < m) :
    f (m^2) = 2 * f m := by
  simpa using score_pow s hm 2

theorem four_copies (f : ℕ → ℝ) (s : IsScore f) (m : ℕ) (hm : 0 < m) :
    f (m^4) = 4 * f m := by
  simpa using score_pow s hm 4

/-- The same comparison law and the same grid work with every nonnegative γ. -/
theorem shared_grid {γ : ℝ} (hg : 0 ≤ γ) :
    ∃ (f : ℕ → ℝ) (h : ℝ → ℝ), IsScore f ∧ Score h ∧ Invariant h ∧ h 1 = γ ∧
      (∀ n : ℕ, 0 < n → f n = h (Real.sqrt (Real.log n))) ∧ f 2 = γ * Real.log 2 := by
  refine ⟨fun n => γ * Real.log n, fun t => t^2 * γ, log_score hg,
    ⟨by ring, fun t => by ring⟩, every_scale γ, by ring, ?_, by norm_num⟩
  intro n _
  dsimp only
  rw [Real.sq_sqrt (Real.log_natCast_nonneg n), mul_comm]

/-- The area response and the temperature share an energy normalization. -/
theorem product_of_responses (G w : ℝ) {p c L : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hL : 0 < L) :
    (8*p*G*L/c^4) * (w*c/(2*p*L)) = 4 * (G*w/c^3) := by
  field_simp
  ring

/-- Input equations for horizon mechanics, detector temperature and reversible
entropy balance are explicit hypotheses. No empirical law follows from this lemma. -/
theorem conditional_area (G w : ℝ) {p c L dE dA ds thermal : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hL : 0 < L)
    (mechanics : dA = -(8*p*G*L/c^4)*dE)
    (temperature : thermal = w*c/(2*p*L))
    (balance : thermal*ds = -dE) :
    dA = 4 * (G*w/c^3) * ds := by
  calc
    dA = (8*p*G*L/c^4) * (thermal * ds) := by rw [balance, mechanics]; ring
    _ = _ := by rw [← mul_assoc, temperature, product_of_responses G w hp hc hL]

theorem matched_reference {b : ℝ} (hb : 0 < b) (E T : ℝ) : (b*E)/(b*T) = E/T :=
  mul_div_mul_left E T hb.ne'

/-- The difference law leaves one additive constant. -/
theorem constant_of_increments {ι : Type*} (A s : ι → ℝ) (u : ℝ) (o : ι)
    (law : ∀ x, s x - s o = (A x - A o) / (4*u)) :
    ∃ C : ℝ, ∀ x, s x = A x / (4*u) + C := by
  refine ⟨s o - A o / (4*u), fun x => ?_⟩
  have h := law x
  rw [sub_div] at h
  linarith

end R2D190.Bridge
