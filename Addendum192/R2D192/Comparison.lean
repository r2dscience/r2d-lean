import R2D192.Background

/-!
# When do equal calibrations count as the same unit?

The score J is a proposed joint comparison. Neither the interpretation of
this score as horizon area nor access to a particular continuation follows
from the theorem. Lengths and offsets enter as signed real numbers.
-/
noncomputable section
namespace R2D192

open Real

def SameAfter (J : ℝ → ℝ → ℝ) (P : ℝ) : Prop :=
  ∀ u v : ℝ, J (P + u) v = J u (P + v)

def Transfer (J : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b t : ℝ, J (a + t) (b - t) = J a b

/-- No assumption about a mixed coefficient is needed for this implication. -/
theorem transfer_square {J : ℝ → ℝ → ℝ} (axis : ∀ a, J a 0 = a^2) :
    Transfer J ↔ ∀ a b, J a b = (a+b)^2 := by
  constructor
  · intro h a b
    have e := h a b b
    rw [sub_self, axis] at e
    exact e.symm
  · intro h a b t
    rw [h, h]
    ring

theorem subtract_one {J : ℝ → ℝ → ℝ} {P : ℝ} (h0 : J 0 0 = 0)
    (same : SameAfter J P) : J (-P) P = 0 := by
  have h := same (-P) 0
  simpa only [add_neg_cancel, add_zero, h0, eq_comm] using h

/-- For this conclusion, the full continuation condition can be
weakened to just one permitted comparison, the offset (-P,0). -/
theorem null_iff_four {P A B : ℝ} (balanced : A + B = 4*P^2) :
    A - B = 4*P^2 ↔ B = 0 := by
  constructor <;> intro h <;> linarith

theorem crossover_bound {P A B : ℝ} (balanced : A + B = 4*P^2)
    (nonneg : 0 ≤ B) : A - B ≤ 4*P^2 := by linarith

theorem one_offset {J : ℝ → ℝ → ℝ} {P : ℝ} (h0 : J 0 0 = 0)
    (balanced : J P P + J (-P) P = 4*P^2) :
    J P P - J (-P) P = 4*P^2 ↔ J (P + -P) 0 = J (-P) (P+0) := by
  rw [null_iff_four balanced, add_neg_cancel, add_zero, h0, eq_comm]

theorem frequency_transfer {P A B q g D : ℝ}
    (product : q*g = P^2) (balanced : A+B = 2*(q^2+g^2))
    (stable : A-B = D) (full : D = 4*P^2) :
    A = (q+g)^2 ∧ B = (q-g)^2 := by
  constructor <;> nlinarith

/-- A candidate joint score with the same separate unit calibrations. -/
def joint (r a b : ℝ) := a^2 + b^2 + 2*r*a*b

theorem joint_axes (r a : ℝ) :
    joint r a 0 = a^2 ∧ joint r 0 a = a^2 := by
  unfold joint
  constructor <;> ring

theorem joint_symmetries (r a b : ℝ) :
    joint r a b = joint r b a ∧ joint r (-a) (-b) = joint r a b := by
  unfold joint
  constructor <;> ring

theorem joint_average (r a b : ℝ) :
    joint r a b + joint r (-a) b = 2*(a^2+b^2) := by
  unfold joint
  ring

theorem weighted_squares (r a b : ℝ) :
    joint r a b = (1+r)/2*(a+b)^2 + (1-r)/2*(a-b)^2 := by
  unfold joint
  ring

theorem joint_nonnegative {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1) (a b : ℝ) :
    0 ≤ joint r a b := by
  rw [weighted_squares]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))

theorem joint_contrast (r q g : ℝ) :
    joint r q g - joint r (-q) g = 4*r*(q*g) := by
  unfold joint
  ring

theorem joint_residual (r P : ℝ) : joint r (-P) P = 2*(1-r)*P^2 := by
  unfold joint
  ring

theorem duplicate_iff {r P : ℝ} (hp : 0 < P) :
    SameAfter (joint r) P ↔ r = 1 := by
  constructor
  · intro h
    have hn := subtract_one (by simp [joint]) h
    rw [joint_residual] at hn
    have ht := (mul_eq_zero.mp hn).resolve_right (sq_pos_of_pos hp).ne'
    linarith
  · rintro rfl u v
    unfold joint
    ring

theorem duplicate_iff_full {r P : ℝ} (hp : 0 < P) :
    SameAfter (joint r) P ↔ joint r P P - joint r (-P) P = 4*P^2 := by
  rw [duplicate_iff hp, joint_contrast, ← sq P]
  constructor
  · intro h
    rw [h, mul_one]
  · intro h
    have e := mul_right_cancel₀ (sq_pos_of_pos hp).ne' h
    linarith

theorem alternative_score {r : ℝ} (hr : 0 ≤ r) :
    Calibration.IsScore (fun n => 4*r*log n) :=
  Calibration.log_score (by positivity)

theorem half_example (q g P : ℝ) :
    joint (1/2) q g - joint (1/2) (-q) g = 2*(q*g) ∧
      joint (1/2) (-P) P = P^2 := by
  rw [joint_contrast, joint_residual]
  constructor <;> ring

/-- A scalar relabelling that exchanges two answers twice restores
the original unit. Forward nesting alone never applies two changes. -/
theorem scalar_swap {s : ℝ} (twice : s*s = 1) (distinct : s ≠ 1) : s = -1 := by
  have e : (s-1)*(s+1) = 0 := by nlinarith
  have t := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr distinct)
  linarith


/-- Addendum 190's opening test applied to the two equal isolated lengths. -/
theorem one_under_continuations (J : ℝ → ℝ → ℝ) (P : ℝ) :
    Response.Through (fun _ : Bool => ()) (fun s (t : ℝ × ℝ) =>
      if s then J (P+t.1) t.2 else J t.1 (P+t.2)) ↔ SameAfter J P := by
  rw [Response.one_iff]
  constructor
  · intro h u v
    exact h (u,v)
  · intro h t
    exact h t.1 t.2

/-- An unobserved ruler designation cannot be used by a common
continuation. The test need only allow the one offset at crossover. -/
theorem calibrated_contrast {J : ℝ → ℝ → ℝ} {P q g : ℝ}
    (hp : 0 < P) (h0 : J 0 0 = 0)
    (balanced : J P P + J (-P) P = 4*P^2)
    (fixed : q*g = P^2)
    (independent : J q g - J (-q) g = J P P - J (-P) P) :
    (J q g - J (-q) g) / (q*g) = 4 ↔ J (P + -P) 0 = J (-P) (P+0) := by
  rw [independent, fixed, div_eq_iff (sq_pos_of_pos hp).ne', one_offset h0 balanced]

/-- The same frequency rescaling distinguishes the two calibrating
functions, even when their isolated values agree at the initial setting. -/
theorem unequal_after_double {P : ℝ} (hp : 0 < P) : P / 2 ≠ 2 * P := by linarith

/-- A strictly positive square contrast for both signs cannot describe
two successive changes of one persistent comparison whose sign flips. -/
theorem persistent_pair (J : ℝ → ℝ → ℝ) (q g : ℝ)
    (first : 0 < J q g - J (-q) g) : J (-q) g - J q g < 0 := by linarith

end R2D192
