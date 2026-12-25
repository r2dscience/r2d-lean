import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Sum

/-!
# A binary count before any spatial assignment

The index m is the half-size of the balanced assignment list. All formulas
involving the shared spacing use m > 0, including the Wallis comparison.
-/
namespace R2D206.Multiplicity
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped Real Topology

def peak (m : ℕ) : ℕ := (2*m).choose m

def coefficient (m : ℕ) : ℝ := (16:ℝ)^m / (m * (peak m : ℝ)^2)

def mass (m : ℕ) : ℝ :=
  (∑ j ∈ range (2*m + 1), ((2*m).choose j : ℝ) / peak m) / Real.sqrt m

theorem peak_pos (m : ℕ) : 0 < peak m := Nat.choose_pos (by omega)

theorem largest (m j : ℕ) : (2*m).choose j ≤ peak m := by
  have h := Nat.choose_le_middle j (2*m)
  rw [show 2*m/2 = m by omega] at h
  exact h

theorem assignments (m : ℕ) :
    ∑ j ∈ range (2*m+1), (2*m).choose j = 4^m := by
  rw [Nat.sum_range_choose, pow_mul]
  norm_num

theorem mass_formula (m : ℕ) :
    mass m = (4:ℝ)^m / peak m / Real.sqrt m := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (assignments m)
  push_cast at h
  rw [mass, ← Finset.sum_div, h]

theorem mass_sq (m : ℕ) : mass m ^ 2 = coefficient m := by
  rw [mass_formula, div_pow, div_pow, Real.sq_sqrt (by positivity),
      coefficient, ← pow_mul, mul_comm m 2, pow_mul]
  norm_num
  ring

theorem paired_count (m : ℕ) :
    (∑ i ∈ range (2*m+1), ∑ j ∈ range (2*m+1),
       ((2*m).choose i : ℝ) / peak m * (((2*m).choose j : ℝ) / peak m)) /
       m = coefficient m := by
  rw [← mass_sq, mass, div_pow, Real.sq_sqrt (by positivity), sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem wallis_identity (m : ℕ) (hm : 0 < m) :
    coefficient m = (2 + 1 / (m : ℝ)) * Real.Wallis.W m := by
  have hc : (peak m : ℝ) * m.factorial * m.factorial = (Nat.factorial (2*m) : ℝ) := by
    have e := Nat.choose_mul_factorial_mul_factorial (n := 2*m) (k := m) (by omega)
    rw [show 2*m-m = m by omega] at e
    exact_mod_cast e
  have hp : 0 < (peak m : ℝ) := by exact_mod_cast peak_pos m
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  rw [coefficient, Real.Wallis.W_eq_factorial_ratio, ← hc, pow_mul]
  norm_num
  field_simp
  ring

theorem ratio_step (m : ℕ) (hm : 0 < m) :
    coefficient (m+1) = coefficient m * (1 - 1 / (2*(m : ℝ)+1)^2) := by
  rw [wallis_identity m hm, wallis_identity (m+1) (by omega), Real.Wallis.W_succ]
  push_cast
  field_simp
  ring

theorem coefficient_limit : Tendsto coefficient atTop (𝓝 π) := by
  have t := (tendsto_const_nhds (x := (2 : ℝ)) |>.add
    tendsto_one_div_atTop_nhds_zero_nat).mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [show ((2:ℝ)+0)*(π/2) = π by ring] at t
  exact t.congr' <| (eventually_gt_atTop 0).mono fun m hm => (wallis_identity m hm).symm

theorem mass_limit : Tendsto mass atTop (𝓝 (Real.sqrt π)) := by
  refine coefficient_limit.sqrt.congr' <| Eventually.of_forall fun n => ?_
  change Real.sqrt (coefficient n) = mass n
  rw [← mass_sq, Real.sqrt_sq]
  rw [mass_formula]
  positivity

end
end R2D206.Multiplicity
