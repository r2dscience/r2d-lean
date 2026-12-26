import R2D212.Mercury
import Mathlib.Tactic.NormNum

/-! ## Nominal Mercury inputs from (210.29)
This uses the decimal inputs as exact real numbers. It specializes the
inequalities of the spherical model. No fitted range enters these bounds. -/
namespace R2D212.Nominal
open Real R2D212.Shell R2D212.Clock
noncomputable section
set_option autoImplicit false

def e : ℝ := 0.20563593
def p : ℝ := 0.38709927 * 149597870700 * (1 - e^2)
def μ : ℝ := 132712440041279419000
def x := μ / (299792458^2 * p)
def K := √(p^3/μ) * √(R2D212.Turns.disc x e)

theorem in_band : Band x e := by
  constructor <;> norm_num [x, μ, p, e]

theorem scale_pos : 0 < K :=
  physical_scale in_band (by norm_num [p, e]) (by norm_num [μ])

theorem shell_metres : 295.08711 < p * gain x e ∧ p * gain x e < 295.08713 := by
  norm_num [gain, x, μ, p, e]

theorem clock_signs :
    0 < outwardCoefficient x e (weight x K) ∧ periodCoefficient x e (weight x K) < 0 :=
  ⟨outward_pos in_band scale_pos, period_neg in_band scale_pos⟩

theorem opposite_times {a : ℝ} (ha : 0 < a) :
    time x e K 0 (π/2) < time x e K a (π/2) ∧
    time x e K a (2*π) < time x e K 0 (2*π) :=
  later_and_sooner in_band scale_pos ha

theorem smaller_tangent :
    let A := outwardCoefficient x e (weight x K)
    let T := p * (gain x e - A / weight x K 0)
    0 < T ∧ T < p * gain x e := by
  have h := reduced_angle (weight_pos in_band scale_pos (q := 0) (by norm_num) (by norm_num))
    clock_signs.1 (clock_bound in_band scale_pos)
  have hp : 0 < p := by norm_num [p, e]
  exact ⟨mul_pos hp h.1, mul_lt_mul_of_pos_left h.2 hp⟩

end
end R2D212.Nominal
