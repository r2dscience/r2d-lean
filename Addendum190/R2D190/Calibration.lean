import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The area scale left open by counting

The score of a positive multiplicity is monotone and adds under unrestricted
products. These two hypotheses fix the logarithmic dependence. Comparing
two scores of contrasts fixes the area coefficient only if an additional
calibration identifies that coefficient with the ratio of those scores.
-/

namespace R2D190.Calibration

open Real

/-- Positive counts are the domain. No condition is placed on the value at zero. -/
structure IsScore (f : ℕ → ℝ) : Prop where
  mono : ∀ {m n : ℕ}, 0 < m → m ≤ n → f m ≤ f n
  product : ∀ {m n : ℕ}, 0 < m → 0 < n → f (m * n) = f m + f n

variable {f : ℕ → ℝ} {m n : ℕ}

theorem score_one (s : IsScore f) : f 1 = 0 := by
  have h := s.product (m := 1) (n := 1) (by decide) (by decide)
  rw [one_mul] at h
  linarith

theorem score_nonneg (s : IsScore f) (hn : 0 < n) : 0 ≤ f n := by
  rw [← score_one s]
  exact s.mono (by decide) hn

theorem score_pow (s : IsScore f) (hn : 0 < n) (k : ℕ) :
    f (n ^ k) = (k : ℝ) * f n := by
  induction k with
  | zero => simp [score_one s]
  | succ k ih =>
    rw [pow_succ, s.product (pow_pos hn k) hn, ih, Nat.cast_succ, add_mul, one_mul]

/-- Place n^k between consecutive powers of m. The upper error in the
cross-multiplied comparison is independent of the number k of copies. -/
theorem power_bound (s : IsScore f) (hn : 0 < n) (hm : 1 < m) (k : ℕ) :
    (k : ℝ) * (f n * log m - f m * log n) ≤ f m * log m := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hmLog : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  let r := (k : ℝ) * log n / log m
  let j := ⌊r⌋₊
  have hr : 0 ≤ r :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg k) (log_natCast_nonneg n)) hmLog.le
  have lo : (j : ℝ) * log m ≤ (k : ℝ) * log n :=
    (le_div_iff₀ hmLog).mp (Nat.floor_le hr)
  have hi : (k : ℝ) * log n < ((j : ℝ) + 1) * log m :=
    (div_lt_iff₀ hmLog).mp (Nat.lt_floor_add_one r)
  have hpow : n ^ k ≤ m ^ (j + 1) := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, Nat.cast_pow]
    apply (log_le_log_iff (pow_pos (Nat.cast_pos.mpr hn) k)
      (pow_pos (Nat.cast_pos.mpr hm0) (j + 1))).mp
    rw [log_pow, log_pow, Nat.cast_succ]
    exact hi.le
  have h := s.mono (pow_pos hn k) hpow
  rw [score_pow s hn, score_pow s hm0, Nat.cast_succ] at h
  linarith only [mul_le_mul_of_nonneg_right h hmLog.le,
    mul_le_mul_of_nonneg_left lo (score_nonneg s hm0)]

theorem score_cross_le (s : IsScore f) (hn : 0 < n) (hm : 1 < m) :
    f n * log m ≤ f m * log n := by
  by_contra! bad
  have hd := sub_pos.mpr bad
  obtain ⟨k, hk⟩ := exists_nat_gt (f m * log m / (f n * log m - f m * log n))
  exact (not_lt_of_ge (power_bound s hn hm k)) ((div_lt_iff₀ hd).mp hk)

/-- The score of a doubling fixes all positive integer scores. -/
theorem score_log (s : IsScore f) (hn : 0 < n) :
    f n = (f 2 / log 2) * log n := by
  by_cases he : n = 1
  · simp [he, score_one s]
  have h : 1 < n := lt_of_le_of_ne hn (Ne.symm he)
  have e := le_antisymm (score_cross_le s hn (m := 2) (by decide))
    (score_cross_le s (n := 2) (by decide) h)
  rw [div_mul_eq_mul_div, eq_div_iff (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  simpa using e

/-- Every nonnegative multiplier obeys the same two requirements. -/
theorem log_score {γ : ℝ} (hγ : 0 ≤ γ) : IsScore (fun n => γ * log n) where
  mono := fun hm hmn =>
    mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)) hγ
  product := by
    intro a b ha hb
    rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne', mul_add]

theorem score_iff :
    IsScore f ↔ ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n : ℕ, 0 < n → f n = γ * log n := by
  constructor
  · intro s
    exact ⟨f 2 / log 2, div_nonneg (score_nonneg s (by decide))
      (log_nonneg (by norm_num)), fun _ hn => score_log s hn⟩
  · rintro ⟨γ, hγ, hf⟩
    constructor
    · intro a b ha hab
      rw [hf a ha, hf b (ha.trans_le hab)]
      exact (log_score hγ).mono ha hab
    · intro a b ha hb
      rw [hf (a * b) (mul_pos ha hb), hf a ha, hf b hb]
      exact (log_score hγ).product ha hb

/-- Signed area change measured in units of a chosen reference area. -/
noncomputable def areaStep (γ : ℝ) (m n : ℕ) : ℝ := γ * log ((n : ℝ) / m)

theorem area_difference (γ : ℝ) (hm : 0 < m) (hn : 0 < n) :
    areaStep γ m n = γ * log n - γ * log m := by
  rw [areaStep, log_div (Nat.cast_pos.mpr hn).ne' (Nat.cast_pos.mpr hm).ne', mul_sub]

theorem score_difference (s : IsScore f) (hm : 0 < m) (hn : 0 < n) :
    f n - f m = areaStep (f 2 / log 2) m n := by
  rw [score_log s hn, score_log s hm, area_difference _ hm hn]

theorem area_chain (γ : ℝ) {k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    areaStep γ m n + areaStep γ n k = areaStep γ m k := by
  rw [area_difference _ hm hn, area_difference _ hn hk, area_difference _ hm hk]
  ring

/-- Giving every realization the same number of copies preserves the increment. -/
theorem area_replication (γ : ℝ) {k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    areaStep γ (k * m) (k * n) = areaStep γ m n := by
  rw [area_difference _ (mul_pos hk hm) (mul_pos hk hn), area_difference _ hm hn,
    Nat.cast_mul, Nat.cast_mul, log_mul (Nat.cast_pos.mpr hk).ne' (Nat.cast_pos.mpr hn).ne',
    log_mul (Nat.cast_pos.mpr hk).ne' (Nat.cast_pos.mpr hm).ne']
  ring

theorem area_doubling (γ : ℝ) (hm : 0 < m) : areaStep γ m (2 * m) = γ * log 2 := by
  rw [area_difference _ hm (mul_pos (by decide) hm), Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr (by decide : 0 < (2 : ℕ))).ne' (Nat.cast_pos.mpr hm).ne',
    Nat.cast_ofNat]
  ring

/-- Different scales really do assign different costs to a doubling. -/
theorem doubling_injective (hm : 0 < m) {γ δ : ℝ} :
    areaStep γ m (2 * m) = areaStep δ m (2 * m) ↔ γ = δ := by
  rw [area_doubling _ hm, area_doubling _ hm]
  exact mul_left_inj' (log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- The matching premise is distinct from the finite score comparison.
Here u and v are the scores of a unit and a double contrast, respectively. -/
theorem doubling_of_match {γ u v : ℝ} (hm : 0 < m) (hu : 0 < u)
    (contrast : v = 4 * u) (matching : γ = v / u) (areaUnit : ℝ) :
    areaUnit * areaStep γ m (2 * m) = 4 * areaUnit * log 2 := by
  have hg : γ = 4 := by rw [matching, contrast, mul_div_cancel_right₀ _ hu.ne']
  rw [area_doubling _ hm, hg]
  ring

end R2D190.Calibration
