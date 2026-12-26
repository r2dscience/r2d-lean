import R2D213.Wallis

/-!
# Weighted balanced agreements

A finite first-moment bound and a reciprocal-moment bound suffice to squeeze
the weighted central coefficients. Neither estimate presupposes a density
approximation for the weights.
-/

open Finset
open scoped Real

namespace R2D213.Bounds

/-- Fraction of equal occupancies in a pair of balanced binary readings. -/
noncomputable def c (j : ℕ) : ℝ := (Nat.choose (2*j) j : ℝ) / 4^j

theorem c_pos (j : ℕ) : 0 < c j := by
  have hc : 0 < (Nat.choose (2*j) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (show j ≤ 2*j by omega)
  unfold c
  positivity

theorem c_step (j : ℕ) : c j = c (j+1) + c j / (2*((j : ℝ)+1)) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.succ_mul_centralBinom_succ j)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  push_cast at h
  unfold c
  rw [pow_succ]
  field_simp
  linear_combination -2 * (4:ℝ)^j * 4^j * h

theorem c_le_one (j : ℕ) : c j ≤ 1 := by
  induction j with
  | zero => norm_num [c]
  | succ j ih =>
    have h : 0 < c j / (2*((j : ℝ)+1)) := div_pos (c_pos j) (by positivity)
    linarith only [c_step j, ih, h]

theorem upper_cancel {j : ℕ} (hj : 0 < j) : Wallis.upper j * j * c j ^ 2 = 1 := by
  have hc : 0 < (Nat.choose (2*j) j : ℝ) := by
    exact_mod_cast Nat.choose_pos (show j ≤ 2*j by omega)
  rw [Wallis.upper, c, div_pow, ← pow_mul, mul_comm j 2, pow_mul, show (4:ℝ)^2 = 16 by norm_num]
  field_simp
  ring

theorem c_lower (j : ℕ) : 1 ≤ π * ((j : ℝ)+1) * c j ^ 2 := by
  by_cases hj : j = 0
  · subst j
    have h := (Wallis.bounds (n := 1) (by decide)).1
    norm_num [Wallis.lower, Wallis.upper, Nat.choose] at h
    norm_num [c]
    linarith
  have hpos : 0 < j := Nat.pos_of_ne_zero hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpos
  have hr : (0 : ℝ) < j := by exact_mod_cast hpos
  have hs : (j : ℝ) ≤ (1 - 1 / (4 * (j : ℝ))) * (j+1) := by
    have hy : ((j : ℝ)+1) / (4*j) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hj1]
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hy]
  calc
    1 = Wallis.upper j * j * c j ^ 2 := (upper_cancel hpos).symm
    _ ≤ Wallis.lower j * (j+1) * c j ^ 2 := by
      rw [Wallis.lower, mul_assoc (Wallis.upper j) (1 - _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (Wallis.upper_pos hpos).le) (sq_nonneg _)
    _ ≤ π * (j+1) * c j ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Wallis.bounds hpos).1 (by positivity)) (sq_nonneg _)

theorem c_upper (j : ℕ) : π * ((j : ℝ)+1) * c (j+1) ^ 2 ≤ 1 := by
  have hpos := Nat.succ_pos j
  have h := upper_cancel hpos
  push_cast at h
  calc
    _ ≤ Wallis.upper (j+1) * ((j : ℝ)+1) * c (j+1) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Wallis.bounds hpos).2 (by positivity)) (sq_nonneg _)
    _ = 1 := h


/-- The scalar tangent estimate uses only positivity and a square. -/
theorem tangent {x y : ℝ} (hx : 0 < x) (h : 1 ≤ y*x^2) :
    3 - y ≤ 2*x := by
  apply (mul_le_mul_iff_of_pos_right (pow_pos hx 2)).mp
  linarith only [h, mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 2*x+1 by positivity)]

theorem tangent_lower (j : ℕ) {m : ℝ} (hm : 0 < m) :
    (3 - ((j : ℝ)+1)/(m+1)) / (2 * Real.sqrt (π*(m+1))) ≤ c j := by
  have h : 1 ≤ (((j : ℝ)+1)/(m+1)) * (Real.sqrt (π*(m+1)) * c j)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    convert c_lower j using 1
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  have hx := mul_pos (Real.sqrt_pos.mpr (show 0 < π*(m+1) by positivity)) (c_pos j)
  linarith only [tangent hx h]

theorem tangent_upper (j : ℕ) {m : ℝ} (hm : 0 < m) :
    c (j+1) ≤ (1 + m/((j : ℝ)+1)) / (2 * Real.sqrt (π*m)) := by
  have h : (Real.sqrt (π*m) * c (j+1))^2 ≤ m / ((j : ℝ)+1) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (c_upper j) hm.le]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h, sq_nonneg (Real.sqrt (π*m) * c (j+1) - 1)]

theorem pointwise_upper (j : ℕ) {m : ℝ} (hm : 0 < m) :
    c j ≤ (1 + m/((j : ℝ)+1)) / (2 * Real.sqrt (π*m)) +
      1 / (2*((j : ℝ)+1)) := by
  rw [c_step j]
  exact add_le_add (tangent_upper j hm)
    (div_le_div_of_nonneg_right (c_le_one j) (by positivity))

/-- The mean alone suffices for the lower estimate. -/
theorem weighted_lower {N : ℕ} {m : ℝ} {w : ℕ → ℝ}
    (hm : 0 < m) (hw : ∀ j ∈ range (N+1), 0 ≤ w j)
    (hs : ∑ j ∈ range (N+1), w j = 1)
    (hmean : ∑ j ∈ range (N+1), w j * ((j : ℝ)+1) = m+1) :
    1 / Real.sqrt (π*(m+1)) ≤ ∑ j ∈ range (N+1), w j * c j := by
  calc
    _ = (3 * (∑ j ∈ range (N+1), w j) -
        (∑ j ∈ range (N+1), w j * ((j : ℝ)+1)) / (m+1)) /
        (2 * Real.sqrt (π*(m+1))) := by
      rw [hs, hmean, div_self (show m+1 ≠ 0 by positivity)]
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum ?_
      intro j hj
      convert mul_le_mul_of_nonneg_left (tangent_lower j hm) (hw j hj) using 1
      ring

/-- The reciprocal moment controls the upper estimate, including the zero class. -/
theorem weighted_upper {N : ℕ} {m : ℝ} {w : ℕ → ℝ}
    (hm : 0 < m) (hw : ∀ j ∈ range (N+1), 0 ≤ w j)
    (hs : ∑ j ∈ range (N+1), w j = 1)
    (hrecip : ∑ j ∈ range (N+1), w j / ((j : ℝ)+1) ≤ 1/m) :
    (∑ j ∈ range (N+1), w j * c j) ≤ 1 / Real.sqrt (π*m) + 1/(2*m) := by
  calc
    _ ≤ ((∑ j ∈ range (N+1), w j) +
          m * (∑ j ∈ range (N+1), w j / ((j : ℝ)+1))) / (2 * Real.sqrt (π*m)) +
          (∑ j ∈ range (N+1), w j / ((j : ℝ)+1)) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro j hj
      convert mul_le_mul_of_nonneg_left (pointwise_upper j hm) (hw j hj) using 1
      field_simp
      ring
    _ ≤ (1 + m * (1/m)) / (2 * Real.sqrt (π*m)) + (1/m)/2 := by
      rw [hs]
      exact add_le_add
        (div_le_div_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrecip hm.le)) (by positivity))
        (div_le_div_of_nonneg_right hrecip (by positivity))
    _ = _ := by
      rw [mul_one_div_cancel hm.ne']
      ring

/-- Finite weighted squeeze, before choosing a law for the mixing count. -/
theorem weighted {N : ℕ} {m : ℝ} {w : ℕ → ℝ}
    (hm : 0 < m) (hw : ∀ j ∈ range (N+1), 0 ≤ w j)
    (hs : ∑ j ∈ range (N+1), w j = 1)
    (hmean : ∑ j ∈ range (N+1), w j * ((j : ℝ)+1) = m+1)
    (hrecip : ∑ j ∈ range (N+1), w j / ((j : ℝ)+1) ≤ 1/m) :
    1 / Real.sqrt (π*(m+1)) ≤ ∑ j ∈ range (N+1), w j * c j ∧
    (∑ j ∈ range (N+1), w j * c j) ≤ 1 / Real.sqrt (π*m) + 1/(2*m) :=
  ⟨weighted_lower hm hw hs hmean, weighted_upper hm hw hs hrecip⟩

example : c 0 = 1 ∧ c 1 = 1/2 ∧ c 2 = 3/8 := by
  norm_num [c, Nat.choose]

example : 1 / Real.sqrt (π*(1/2+1)) ≤ 3/4 ∧
    (3:ℝ)/4 ≤ 1 / Real.sqrt (π*(1/2)) + 1/(2*(1/2)) := by
  have h := weighted (N := 1) (m := 1/2) (w := fun _ => 1/2)
    (by norm_num) (by intros; norm_num) (by norm_num [sum_range_succ])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  rw [show (∑ j ∈ range (1+1), (1:ℝ)/2 * c j) = 3/4 by norm_num [c, Nat.choose, sum_range_succ]] at h
  exact h

end R2D213.Bounds
