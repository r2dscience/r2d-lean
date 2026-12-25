import R2D210.Mercury
import R2D210.Orbit

/-! # The value of the integral and the four-point estimate at the nominal inputs -/
namespace R2D210.Certificate
open R2D210.Mercury R2D210.Orbit R2D210.Mean
noncomputable section
set_option autoImplicit false

theorem eccentric : |e| ≤ 1 := by
  rw [abs_of_pos eccentricity.1]
  exact eccentricity.2.le

theorem integral :
    42.98048057139 < century (advance x e) ∧ century (advance x e) < 42.98048057140 :=
  full (integral_bound eccentric domain.1.le domain.2)

theorem any_origin (a : ℝ) :
    42.98048057139 < century (four x e a) ∧ century (four x e a) < 42.98048057140 :=
  full (four_bound a eccentric domain.1.le domain.2)

theorem difference (a : ℝ) :
    |century (four x e a) - century (advance x e)| < 0.00000000001 := by
  obtain ⟨h₁,h₂⟩ := integral
  obtain ⟨h₃,h₄⟩ := any_origin a
  rw [abs_lt]
  constructor <;> linarith

theorem radial_part :
    14.32682513657 < century (3*x) - century (2*x) ∧
    century (3*x) - century (2*x) < 14.32682513660 := by
  constructor <;> linarith [leading.1,leading.2,flat_radial.1,flat_radial.2]
end
end R2D210.Certificate
