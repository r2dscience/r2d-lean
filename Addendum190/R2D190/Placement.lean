import R2D190.Pairs

/-! # A fixed placement, pooled placements, and separate placements -/
noncomputable section
namespace R2D190.Placement
open Pairs Finset
variable {r : ℕ} {M : Table 3} {h : ℝ → ℝ}

/-- Difference of the two reported means. The theorems require r > 0. -/
def delta (M : Table 3) (r : ℕ) (h : ℝ → ℝ) (i j : Fin 3) : ℝ :=
  gap M h i j 1 (1/2) / (3 * r)

theorem triple_gap (H : Balanced M r) (S : Score h) (i j : Fin 3) :
    gap M h i j 1 (1/2) = (M i j : ℝ) * h 2 - (r + (M i j : ℝ)) * h 1 := by
  rw [gap_formula H S, mul_one, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Nat.cast_ofNat]
  ring

theorem mean_gap (H : Balanced M r) (hr : 0 < r) (S : Score h) (i j : Fin 3) :
    3 * (r : ℝ) * delta M r h i j =
      M i j * h 2 - (r + (M i j : ℝ)) * h 1 := by
  unfold delta
  rw [mul_div_cancel₀ _ (by positivity : (3:ℝ) * r ≠ 0), triple_gap H S]

theorem vanishes (H : Balanced M r) (hr : 0 < r) (S : Score h) (i j : Fin 3) :
    delta M r h i j = 0 ↔
      (M i j : ℝ) * h 2 = (r + (M i j : ℝ)) * h 1 := by
  rw [delta, div_eq_zero_iff, or_iff_left (by positivity : (3:ℝ) * r ≠ 0),
    triple_gap H S, sub_eq_zero]

theorem must_meet (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    {i j : Fin 3} (e : delta M r h i j = 0) : 0 < M i j := by
  have d := (vanishes H hr S i j).mp e
  by_contra! a
  rw [Nat.eq_zero_of_le_zero a, Nat.cast_zero, zero_mul, add_zero] at d
  exact (by positivity : (0:ℝ) < r * h 1).ne d

theorem fixed_ratio (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    {i j : Fin 3} (e : delta M r h i j = 0) :
    h 2 / h 1 = 1 + (r : ℝ) / M i j := by
  have hm := must_meet H hr S hp e
  have d := (vanishes H hr S i j).mp e
  field_simp
  linarith

theorem four_iff_third (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    {i j : Fin 3} (e : delta M r h i j = 0) :
    h 2 = 4 * h 1 ↔ 3 * M i j = r := by
  have hm : 0 < (M i j : ℝ) := by exact_mod_cast must_meet H hr S hp e
  have d := (vanishes H hr S i j).mp e
  constructor
  · intro h4
    rw [h4] at d
    have : 3 * (M i j : ℝ) = r := by
      apply mul_right_cancel₀ hp.ne'
      linarith
    exact_mod_cast this
  · intro ht
    have t : 3 * (M i j : ℝ) = r := by exact_mod_cast ht
    rw [← t] at d
    apply mul_left_cancel₀ hm.ne'
    linarith

/-- Pooling the three placements weights them equally, not by observed score. -/
theorem pooled_gap (H : Balanced M r) (hr : 0 < r) (S : Score h) (i : Fin 3) :
    (∑ j, delta M r h i j) / 3 = (h 2 - 4 * h 1) / 9 := by
  have pos : (0:ℝ) < r := by exact_mod_cast hr
  have sum := Finset.sum_congr (s₁ := (univ : Finset (Fin 3))) rfl
    (fun j _ => mean_gap H hr S i j)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib, row_cast H] at sum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at sum
  apply mul_left_cancel₀ pos.ne'
  linarith

theorem pooled_iff (H : Balanced M r) (hr : 0 < r) (S : Score h) (i : Fin 3) :
    (∑ j, delta M r h i j) / 3 = 0 ↔ h 2 = 4 * h 1 := by
  rw [pooled_gap H hr S, div_eq_zero_iff, or_iff_left (by norm_num : (9:ℝ) ≠ 0),
      sub_eq_zero]

theorem separate_iff (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    (i : Fin 3) :
    (∀ j, delta M r h i j = 0) ↔ h 2 = 4 * h 1 ∧ ∀ j, 3 * M i j = r := by
  constructor
  · intro a
    have h4 := (pooled_iff H hr S i).mp (by simp [a])
    exact ⟨h4, fun j => (four_iff_third H hr S hp (a j)).mp h4⟩
  · rintro ⟨h4, hu⟩ j
    have ht : 3 * (M i j : ℝ) = r := by exact_mod_cast hu j
    apply (vanishes H hr S i j).mpr
    rw [h4, ← ht]
    ring

theorem divisibility (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1)
    {i : Fin 3} (e : ∀ j, delta M r h i j = 0) : 3 ∣ r :=
  ⟨M i 0, ((separate_iff H hr S hp i).mp e).2 0 |>.symm⟩

theorem all_placements (H : Balanced M r) (hr : 0 < r) (S : Score h) (hp : 0 < h 1) :
    (∀ i j, delta M r h i j = 0) ↔ h 2 = 4 * h 1 ∧ ∀ i j, 3 * M i j = r := by
  constructor
  · intro e
    exact ⟨((separate_iff H hr S hp 0).mp (e 0)).1,
      fun i => ((separate_iff H hr S hp i).mp (e i)).2⟩
  · rintro ⟨h4, hu⟩ i
    exact (separate_iff H hr S hp i).mpr ⟨h4, hu i⟩

end R2D190.Placement
