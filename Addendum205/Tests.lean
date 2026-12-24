import R2D205
open R2D205 Finset
open scoped BigOperators ArithmeticFunction

example : sign ({2,3,5} : Finset ℕ) = -1 := by decide
example : ∑ A ∈ ({2,3,5} : Finset ℕ).powerset, sign A = 0 := by decide
example : ∑ d ∈ (30 : ℕ).divisors, ArithmeticFunction.moebius d = 0 :=
  moebius_divisor_neutral 30 (by decide)
example : 30*7 ≤ (1000 : ℕ) := by decide
example : ∃ j < 49, 49 ∣ 8311 + j*30 :=
  residue_renewal 49 30 8311 (by decide) (by decide)
example : (V 1000).card = 62 := by native_decide
example : (V 10000).card = 199 := by native_decide
example : 1000/7/5 = 1000/(7*5) := quotient_compose 1000 7 5
example : (V 100000).card ≤ 2*(100000 : ℕ).sqrt := quotient_card_bound 100000
example : min 11 13 = (11 : ℕ) := by decide
example : 11 + 13 - 2 * min (11 : ℕ) 13 = (11-13)+(13-11) := min_unmatched 11 13
example : bin {53,59,61,67,71,73,79,83,89,97} 100 1 = -10 :=
  large_class_one _ (by decide)
example : bin {53,59,61,67,71,73,79,83,89,97} 100 0 = 9 := by
  rw [large_class_zero _ (by decide) (by decide)]
  decide
example : bin {53,59,61,67,71,73,79,83,89,97} 100 100 = 1 :=
  large_class_N _ (by decide)
example : 30 / (∏ p ∈ ({17,19} : Finset ℕ), p) = 0 := by decide
example : C (restrictedMu 30) 1000 =
    ∑ j ∈ Icc 2 1000, D (restrictedMu 30) (1000/j) :=
  carry_recursion _ (by decide)
example : W (restrictedMu 30) 1000 = smoothCount 30 1000 :=
  weighted_smooth_identity 30 1000
example : C (restrictedMu 30) 1000 =
    C (restrictedMu (30*7)) 1000 - C (restrictedMu (30*7)) (1000/7) :=
  C_retain_prime 30 7 1000 (by decide) (by decide)
