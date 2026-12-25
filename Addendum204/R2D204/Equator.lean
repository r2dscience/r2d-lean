import R2D204.Hopf195

/-!
# The two reference choices on the equator

The overlap function on the unit circle is the identity in the chosen
orientation. The winding interpretation of this equality is in §204.13.
-/
noncomputable section
namespace R2D204.Equator
open Complex ComplexConjugate R2D204.Hopf195

def radius : ℝ := Real.sqrt (1 / 2)

def north (z : ℂ) : ℂ × ℂ := (radius, radius * z)
def south (z : ℂ) : ℂ × ℂ := (radius * conj z, radius)
def Rotates (u : ℂ) (x y : ℂ × ℂ) : Prop := y.1 = u * x.1 ∧ y.2 = u * x.2

theorem half : radius * radius = 1 / 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem scale : 2 * (radius : ℂ) * radius = 1 := by
  have h := congrArg Complex.ofReal half
  push_cast at h
  rw [mul_assoc, h]
  norm_num

theorem both_unit {z : ℂ} (hz : normSq z = 1) :
    UnitPair (north z) ∧ UnitPair (south z) := by
  simp only [north, south, UnitPair, normSq_mul, normSq_conj, normSq_ofReal, hz, mul_one, half]
  norm_num

theorem both_project {z : ℂ} (hz : normSq z = 1) :
    hopf (north z) = (z,0) ∧ hopf (south z) = (z,0) := by
  simp only [north, south, hopf, Prod.mk.injEq, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply, normSq_mul, normSq_conj, hz, mul_one, sub_self, and_true]
  constructor
  · rw [← mul_assoc, scale, one_mul]
  · calc
      _ = (2 * (radius : ℂ) * radius) * z := by ring
      _ = z := by rw [scale, one_mul]

/-- No other phase can be used to pass from the second chart to the first. -/
theorem unique_transition {z : ℂ} (hz : normSq z = 1) (u : ℂ) :
    Rotates u (south z) (north z) ↔ u = z := by
  have hr : (radius : ℂ) ≠ 0 := by
    intro h
    have bad := scale
    rw [h, mul_zero] at bad
    exact zero_ne_one bad
  change ((radius : ℂ) = u * (radius * conj z) ∧ (radius : ℂ) * z = u * radius) ↔ u = z
  constructor
  · intro h
    exact mul_right_cancel₀ hr (h.2.symm.trans (mul_comm _ _))
  · rintro rfl
    refine ⟨?_, mul_comm _ _⟩
    rw [mul_left_comm, mul_comm u (conj u), ← normSq_eq_conj_mul_self, hz, ofReal_one, mul_one]

theorem transition_is_identity {f : ℂ → ℂ}
    (h : ∀ z, normSq z = 1 → Rotates (f z) (south z) (north z)) :
    ∀ z, normSq z = 1 → f z = z :=
  fun z hz => (unique_transition hz _).mp (h z hz)

end R2D204.Equator
