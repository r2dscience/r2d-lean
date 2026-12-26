import R2D210.Signal
import R2D210.Mercury

/-! # Nominal angular separation at Mercury's outward crossing

The gain is an angle swept from perihelion per unit profile difference.
The conversion uses milliarcseconds per radian, with no period factor.
-/
namespace R2D210.CrossingMercury
open R2D210.Mercury R2D210.Signal
noncomputable section
set_option autoImplicit false

def mas (v : ℝ) := v * 648000000 / Real.pi

theorem radians :
    0.00000000532067478 < gain x e ∧ gain x e < 0.00000000532067479 := by
  norm_num [gain, x, mu, c, turning_size, e]

theorem milliarcseconds :
    1.0974679535 < mas (gain x e) ∧ mas (gain x e) < 1.0974679536 := by
  unfold mas
  rw [lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor
  · refine lt_trans (mul_lt_mul_of_pos_left Real.pi_lt_d20 (by norm_num)) ?_
    norm_num [gain, x, mu, c, turning_size, e]
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left Real.pi_gt_d20 (by norm_num))
    norm_num [gain, x, mu, c, turning_size, e]

end
end R2D210.CrossingMercury
