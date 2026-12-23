import R2D192.Background

/-!
# A scalar comparison at three reciprocal settings

The scalar marks are fixed for all three settings. Only the two positive
ruler coefficients change. The final two lemmas concern a distinct question:
whether the marks could themselves be logarithmic changes of two lengths
whose product stays fixed.
-/

namespace R2D192

open Real

/-- The final squared read less the initial squared read. -/
noncomputable def scoreDiff (q g x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  (q * x₁ + g * y₁)^2 - (q * x₀ + g * y₀)^2

variable {q g x₀ y₀ x₁ y₁ D S : ℝ}

theorem score_expansion (q g x₀ y₀ x₁ y₁ : ℝ) :
    scoreDiff q g x₀ y₀ x₁ y₁ =
      q^2 * (x₁^2 - x₀^2) + g^2 * (y₁^2 - y₀^2) +
      2 * (q * g) * (x₁ * y₁ - x₀ * y₀) := by
  unfold scoreDiff
  ring

/-- Eliminate the common score and the mixed term. No sign assumption on D
is needed to fix the two magnitudes. -/
theorem fixed_squares (hq : 0 < q) (hg : 0 < g)
    (base : scoreDiff q g x₀ y₀ x₁ y₁ = D)
    (up : scoreDiff (2*q) (g/2) x₀ y₀ x₁ y₁ = D)
    (down : scoreDiff (q/2) (2*g) x₀ y₀ x₁ y₁ = D) :
    x₁^2 = x₀^2 ∧ y₁^2 = y₀^2 := by
  unfold scoreDiff at base up down
  constructor
  · apply mul_left_cancel₀ (sq_pos_of_pos hq).ne'
    linear_combination (16/45) * up + (4/45) * down - (4/9) * base
  · apply mul_left_cancel₀ (sq_pos_of_pos hg).ne'
    linear_combination (4/45) * up + (16/45) * down - (4/9) * base

/-- A positive common score forces reversal of the relative sign. -/
theorem scalar_rigidity (hq : 0 < q) (hg : 0 < g) (hd : 0 < D)
    (base : scoreDiff q g x₀ y₀ x₁ y₁ = D)
    (up : scoreDiff (2*q) (g/2) x₀ y₀ x₁ y₁ = D)
    (down : scoreDiff (q/2) (2*g) x₀ y₀ x₁ y₁ = D) :
    x₁^2 = x₀^2 ∧ y₁^2 = y₀^2 ∧
    x₁ * y₁ = -(x₀ * y₀) ∧ 0 < x₁ * y₁ ∧ D = 4 * (q * g) * (x₁ * y₁) := by
  obtain ⟨hx, hy⟩ := fixed_squares hq hg base up down
  rw [score_expansion, hx, hy, sub_self, sub_self, mul_zero, mul_zero,
    zero_add, zero_add] at base
  have hprod : (x₁ * y₁ - x₀ * y₀) * (x₁ * y₁ + x₀ * y₀) = 0 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, mul_pow, hx, hy, sub_self]
  have hsum : x₁ * y₁ + x₀ * y₀ = 0 := by
    rcases mul_eq_zero.mp hprod with he | he
    · rw [he, mul_zero] at base
      exact (hd.ne base).elim
    · exact he
  have heq : D = 4 * (q * g) * (x₁ * y₁) := by
    linear_combination -base - 2 * (q * g) * hsum
  have hpos : 0 < x₁ * y₁ :=
    pos_of_mul_pos_right (heq ▸ hd : 0 < 4 * (q * g) * (x₁ * y₁))
      (by positivity : 0 ≤ 4 * (q * g))
  exact ⟨hx, hy, eq_neg_of_add_eq_zero_left hsum, hpos, heq⟩

/-- The additional common-square calibration gives the coefficient four. -/
theorem common_square (hq : 0 < q) (hg : 0 < g) (hd : 0 < D)
    (base : scoreDiff q g x₀ y₀ x₁ y₁ = D)
    (up : scoreDiff (2*q) (g/2) x₀ y₀ x₁ y₁ = D)
    (down : scoreDiff (q/2) (2*g) x₀ y₀ x₁ y₁ = D)
    (hx₀ : x₀^2 = S) (hy₀ : y₀^2 = S) :
    D = 4 * (q * g) * S := by
  obtain ⟨hx, hy, _, hpos, heq⟩ := scalar_rigidity hq hg hd base up down
  have hs : 0 ≤ S := hx₀ ▸ sq_nonneg x₀
  have hsquare : (x₁ * y₁)^2 = S^2 := by
    rw [mul_pow, hx, hy, hx₀, hy₀, sq S]
  rw [heq, (sq_eq_sq₀ hpos.le hs).mp hsquare]

variable {q₀ q₁ g₀ g₁ : ℝ}

/-- Actual logarithmic changes of two positive lengths of fixed product
are constrained to be opposite. -/
theorem log_balance (hq₀ : 0 < q₀) (hg₀ : 0 < g₀)
    (hq₁ : 0 < q₁) (hg₁ : 0 < g₁) (fixed : q₁ * g₁ = q₀ * g₀) :
    (log q₁ - log q₀) + (log g₁ - log g₀) = 0 := by
  have h := congrArg log fixed
  rw [log_mul hq₁.ne' hg₁.ne', log_mul hq₀.ne' hg₀.ne'] at h
  linarith

/-- Reversing only the first increment preserves that constraint exactly
when neither length changes. -/
theorem single_reversal_iff (hq₀ : 0 < q₀) (hg₀ : 0 < g₀)
    (hq₁ : 0 < q₁) (hg₁ : 0 < g₁) (fixed : q₁ * g₁ = q₀ * g₀) :
    -(log q₁ - log q₀) + (log g₁ - log g₀) = 0 ↔ q₁ = q₀ ∧ g₁ = g₀ := by
  constructor
  · intro h
    have hb := log_balance hq₀ hg₀ hq₁ hg₁ fixed
    exact ⟨log_injOn_pos hq₁ hq₀ (by linarith), log_injOn_pos hg₁ hg₀ (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    simp

end R2D192
