import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Which turn changes the perihelion?

The convention for the mixed product agrees with Addendum 209. The norm
condition is needed only for lengths, common phase and reference comparisons.
The intermediate focus expression records a Kepler ellipse. Its use here is
algebraic and places no constraint on the path between consecutive minima.
-/

namespace R2D210.Labels
noncomputable section
open Complex
open scoped ComplexConjugate
set_option autoImplicit false

def marker (A B : ℂ) := -2 * A * conj B
def balance (A B : ℂ) := normSq A - normSq B
def focus (A B w : ℂ) := (A*w + conj (B*w))^2

variable {A B s t z : ℂ}

theorem common (ht : normSq t = 1) (A B : ℂ) :
    marker (t*A) (t*B) = marker A B ∧ balance (t*A) (t*B) = balance A B := by
  have hu : t * conj t = 1 := by rw [mul_conj, ht, ofReal_one]
  constructor
  · calc
      marker (t*A) (t*B) = marker A B * (t * conj t) := by
        simp only [marker,map_mul]
        ring
      _ = _ := by rw [hu,mul_one]
  · simp only [balance, normSq_mul, ht, one_mul]

theorem move_origin (A B w t : ℂ) :
    focus (t*A) (t*B) w = focus A B (t*w) := by
  simp only [focus,map_mul]
  ring

theorem reverse (A B w : ℂ) :
    marker (-A) (-B) = marker A B ∧ focus (-A) (-B) w = focus A B w := by
  simp only [marker, focus, map_neg, neg_mul]
  constructor <;> ring

/-- Opposite half-rotations give the full rotation of the directed label. -/
theorem differential (t A B : ℂ) :
    marker (t*A) (conj t*B) = t^2 * marker A B := by
  simp only [marker,map_mul,conj_conj]
  ring

theorem rotate_focus (t A B w : ℂ) :
    focus (t*A) (conj t*B) w = t^2 * focus A B w := by
  simp only [focus,map_mul,conj_conj]
  ring

theorem rotate_balance (ht : normSq t = 1) (A B : ℂ) :
    balance (t*A) (conj t*B) = balance A B := by
  simp only [balance,normSq_mul,normSq_conj,ht,one_mul]

theorem preserve_size (ht : normSq t = 1) (A B : ℂ) :
    normSq (marker (t*A) (conj t*B)) = normSq (marker A B) := by
  rw [differential,normSq_mul,map_pow,ht,one_pow,one_mul]

/-- A further common phase has no effect on the measured rotation. -/
theorem combined (hs : normSq s = 1) (t A B : ℂ) :
    marker ((s*t)*A) ((s*conj t)*B) = t^2 * marker A B := by
  rw [mul_assoc, mul_assoc, (common hs _ _).1, differential]

theorem circular (A B : ℂ) : marker A B = 0 ↔ A = 0 ∨ B = 0 := by
  simp [marker]

/-- A nonzero perihelion label determines the multiplier uniquely. -/
theorem detect (hz : z ≠ 0) (s t : ℂ) : s*z = t*z ↔ s = t :=
  ⟨fun h => mul_right_cancel₀ hz h, fun h => by rw [h]⟩

theorem unchanged (hm : marker A B ≠ 0) (t : ℂ) :
    marker (t*A) (conj t*B) = marker A B ↔ t^2 = 1 := by
  rw [differential]
  simpa only [one_mul] using detect hm (t^2) 1

/-- A moving reference contributes the inverse of its own unit multiplier. -/
theorem moving_reference (q r z C : ℂ) :
    (q*z)*conj (r*C) = (q*conj r)*(z*conj C) := by
  rw [map_mul]
  ring

theorem relative_return (hr : normSq s = 1) (hz : z ≠ 0) {C : ℂ} (hc : C ≠ 0) (q : ℂ) :
    (q*z)*conj (s*C) = z*conj C ↔ q = s := by
  have h : z*conj C ≠ 0 := mul_ne_zero hz (by simpa using hc)
  have h' : conj s ≠ 0 := by
    have hs : s ≠ 0 := by
      intro eq
      simp [eq] at hr
    simpa using hs
  rw [moving_reference]
  have hu : s * conj s = 1 := by rw [mul_conj, hr, ofReal_one]
  have cmp := detect h (q * conj s) (s * conj s)
  rw [show s * conj s * (z * conj C) = z * conj C by rw [hu, one_mul]] at cmp
  exact cmp.trans (detect h' q s)

theorem accumulated (Z : ℕ → ℂ) (q : ℂ) (step : ∀ n, Z (n+1) = q*Z n) (n : ℕ) :
    Z n = q^n*Z 0 := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [step n, ih, pow_succ']; ring

theorem closed (Z : ℕ → ℂ) (q : ℂ) (step : ∀ n, Z (n+1) = q*Z n)
    (h : Z 0 ≠ 0) (n : ℕ) : Z n = Z 0 ↔ q^n = 1 := by
  rw [accumulated Z q step n]
  simpa only [one_mul] using detect h (q^n) 1

end
end R2D210.Labels
