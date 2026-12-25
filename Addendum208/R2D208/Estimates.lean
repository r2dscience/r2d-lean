import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform deficit estimate from the exact adjacent ratio -/
namespace R2D208.Estimates
open Real
set_option autoImplicit false
noncomputable section

theorem log2 {x t : ℝ} (hx : |x| ≤ t) (ht : t ≤ 1/2) :
    |x + x^2/2 + log (1-x)| ≤ 2*t^3 := by
  have h := abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at h
  apply h.trans
  rw [div_le_iff₀ (by linarith : 0 < 1 - |x|)]
  have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have h2 : 0 ≤ t := (abs_nonneg x).trans hx
  nlinarith [mul_nonneg (show 0 ≤ t^3 by positivity) (show 0 ≤ 1/2 - |x| by linarith)]

theorem step {m k J : ℝ} (hm : 0 < m) (hk : 0 ≤ k) (h : k+1 ≤ J)
    (hj : 2*J ≤ m) :
    |m * log ((m+k+1)/(m-k)) - (2*k+1) + (2*k+1)/(2*m)| ≤ 4*J^3/m^2 := by
  have ht : J/m ≤ 1/2 := by rw [div_le_iff₀ hm]; linarith
  have ha := log2 (x:= -((k+1)/m)) (by
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k+1)/m)]
    exact div_le_div_of_nonneg_right h hm.le) ht
  have hb := log2 (x:=k/m) (by
    rw [abs_of_nonneg (by positivity : 0 ≤ k/m)]
    exact div_le_div_of_nonneg_right (by linarith) hm.le) ht
  have e : log ((m+k+1)/(m-k)) = log (1- -((k+1)/m)) - log (1-k/m) := by
    rw [← Real.log_div (by linarith [(div_nonneg (show 0 ≤ k+1 by linarith) hm.le)])
      (by have := (div_lt_one hm).mpr (show k < m by linarith); linarith)]
    congr 1
    field_simp
    ring
  rw [e]
  have bound := (abs_sub _ _).trans (add_le_add ha hb)
  have b := mul_le_mul_of_nonneg_left bound hm.le
  rw [← abs_of_pos hm,← abs_mul] at b
  simp only [abs_of_pos hm] at b
  convert b using 1
  · congr 1
    field_simp
    ring
  · field_simp
    ring

def Increments (q : ℕ → ℕ → ℝ) : Prop :=
  (∀ m, q m 0 = 0) ∧ ∀ m k : ℕ, k < m →
    q m (k+1) - q m k = log (((m:ℝ)+k+1)/(m-(k:ℝ)))

theorem sum_error {q : ℕ → ℕ → ℝ} (hq : Increments q) {m J k : ℕ}
    (hm : 0 < m) (hj : 2*J ≤ m) (hk : k ≤ J) :
    |(m:ℝ)*q m k - (k:ℝ)^2 + (k:ℝ)^2/(2*m)| ≤ k*(4*(J:ℝ)^3/(m:ℝ)^2) := by
  induction k with
  | zero => simp [hq.1]
  | succ k ih =>
    have b := step (m:=m) (k:=k) (J:=J) (by exact_mod_cast hm)
      (by positivity) (by exact_mod_cast hk) (by exact_mod_cast hj)
    rw [← hq.2 m k (by omega)] at b
    push_cast
    have c := add_le_add (ih (by omega)) b
    have d := (abs_add_le _ _).trans c
    convert d using 1
    · congr 1
      ring
    · ring

theorem uniform {q : ℕ → ℕ → ℝ} (hq : Increments q) {m J k : ℕ} {C : ℝ}
    (hm : 0 < m) (hj : 2*J ≤ m) (hk : k ≤ J) (hc : (J:ℝ)^2 ≤ C*m) :
    |(m:ℝ)*q m k - (k:ℝ)^2| ≤ C/2 + 4*C^2 := by
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have a : (k:ℝ) ≤ J := by exact_mod_cast hk
  have b := sum_error hq hm hj hk
  have b1 : (k:ℝ)^2/(2*m) ≤ C/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
    nlinarith
  have b2 : (k:ℝ)*(4*(J:ℝ)^3/(m:ℝ)^2) ≤ 4*C^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)^2)]
    nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ (J:ℝ)^3 by positivity),
      pow_le_pow_left₀ (sq_nonneg _) hc 2]
  rw [abs_le] at b ⊢
  constructor <;> linarith [show 0 ≤ (k:ℝ)^2/(2*m) by positivity]

end
end R2D208.Estimates
