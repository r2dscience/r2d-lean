import R2D199

open R2D199 Finset MeasureTheory Set
open scoped Real BigOperators

def w (i : Fin 5) : ℕ := (4:ℕ).choose i.val

example : (admittedNat w w 6 6 2).card = 5 := by decide
example : ((admittedNat w w 6 6 2).image Prod.fst).card = 3 := by decide
example : (retainedNat w 6 2).card = 3 := by decide
example : ((admittedNat w w 6 6 1).image Prod.fst).card = 1 := by decide
example : ((admittedNat w w 6 6 10).image Prod.fst).card = 5 := by decide

example : projectedCount 3 2 = 2*Real.pi := by rw [projected_three]; ring
example : projectedCount 3 (7^2)/(4*Real.pi*7^2) = 1/4 := quarter_ratio 7 (by norm_num)
example : projectedCount 3 (7^2)/(2*4*Real.pi*7^2) = 1/8 := stretched_eighth 7 (by norm_num)
example : ¬ (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → projectedCount 4 (s+t) =
    projectedCount 4 s + projectedCount 4 t) := by
  rw [projected_additive_iff]; decide

example : (∃ z : ℝ, 7+2*3*z+2*z^2 ≤ 3) := by
  rw [schur_projection_iff 7 3 2 3 (by norm_num)]
  norm_num
example : ¬ (∃ z : ℝ, 7+2*3*z+2*z^2 ≤ 2) := by
  rw [schur_projection_iff 7 3 2 2 (by norm_num)]
  norm_num
example : (∫ x in Ioi (0:ℝ), x^3/(Real.exp x-1)) = Real.pi^4/15 := thermal_sum_integral
