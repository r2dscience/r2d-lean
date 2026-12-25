import R2D208.Binomial

/-! # The opening count, computed with the integer admission test -/
namespace R2D208.Opening
open R2D208.Binomial
set_option autoImplicit false

theorem threshold_pair : threshold 2 1 = 144 ∧ threshold 2 2 = 36 := by decide

theorem first_band : K 2 0 = 1 ∧ K 2 1 = 26 := by
  decide

theorem surrounding_count : 26^6 / 2 = (154457888 : ℕ) := by decide

end R2D208.Opening
