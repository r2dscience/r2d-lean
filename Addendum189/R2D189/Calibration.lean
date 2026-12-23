import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Why the level weights are 1 / k

Assume a finite, nonnegative-coefficient score for every positive class proportion
at most one. The assumptions of logarithmic calibration are stated separately from
the partition construction. The coefficient argument uses only one-sided series.
-/

noncomputable section
namespace R2D189.Calibration

/-- The comparison score adds on products of positive proportions. -/
def Additive (S : ℝ → ℝ) : Prop :=
  ∀ p q, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → S (p * q) = S p + S q

/-- Antitonicity on the domain, including the endpoint one. -/
def Decreasing (S : ℝ → ℝ) : Prop :=
  ∀ p q, 0 < p → p ≤ q → q ≤ 1 → S q ≤ S p

theorem additive_power {S : ℝ → ℝ} (h : Additive S) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (n : ℕ) : S (p ^ n) = n * S p := by
  induction n with
  | zero =>
    have h1 := h 1 1 zero_lt_one le_rfl zero_lt_one le_rfl
    rw [one_mul] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, h _ _ (pow_pos hp _) (pow_le_one₀ hp.le hp1) hp hp1, ih, Nat.cast_succ,
      add_mul, one_mul]

theorem half_sandwich {S : ℝ → ℝ} (ha : Additive S) (hd : Decreasing S)
    (hb : S (1 / 2) = Real.log 2) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {m : ℕ} (lo : (1 / 2 : ℝ) ^ (m + 1) < p) (hi : p ≤ (1 / 2 : ℝ) ^ m) :
    m * Real.log 2 ≤ S p ∧ S p ≤ (m + 1 : ℝ) * Real.log 2 := by
  have h : (0 : ℝ) < 1/2 := by norm_num
  have h1 : (1/2 : ℝ) ≤ 1 := by norm_num
  have hl := hd _ _ hp hi (pow_le_one₀ h.le h1)
  have hu := hd _ _ (pow_pos h _) lo.le hp1
  rw [additive_power ha h h1, hb] at hl
  rw [additive_power ha h h1, hb, Nat.cast_succ] at hu
  exact ⟨hl, hu⟩

theorem bounded_multiples {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra! e
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  have hm := (div_lt_iff₀ (sub_pos.mpr e)).mp hn
  linarith [h n]

/-- A comparison with successive powers of one half determines the entire score. -/
theorem score_log {S : ℝ → ℝ} (ha : Additive S) (hd : Decreasing S)
    (hb : S (1 / 2) = Real.log 2) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    S p = -Real.log p := by
  let L := fun x => -Real.log x
  have hla : Additive L := by
    intro a b h _ k _
    simp [L, Real.log_mul h.ne' k.ne', add_comm]
  have hld : Decreasing L := by
    intro a b h hab _
    exact neg_le_neg (Real.log_le_log h hab)
  have hlb : L (1 / 2) = Real.log 2 := by simp [L, one_div]
  have h (n : ℕ) : n * S p ≤ n * L p + Real.log 2 ∧ n * L p ≤ n * S p + Real.log 2 := by
    have hn := pow_pos hp n
    have hn1 : p ^ n ≤ 1 := pow_le_one₀ hp.le hp1
    obtain ⟨m, lo, hi⟩ := exists_nat_pow_near_of_lt_one hn hn1
      (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
    have hS := half_sandwich ha hd hb hn hn1 lo hi
    have hL := half_sandwich hla hld hlb hn hn1 lo hi
    rw [additive_power ha hp hp1] at hS
    rw [additive_power hla hp hp1] at hL
    constructor <;> linarith
  exact le_antisymm (bounded_multiples fun n => (h n).1)
    (bounded_multiples fun n => (h n).2)

/-- A power series specified only on the open unit interval. -/
def Series (c : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n => c n * x ^ n) (f x)

theorem shift {c : ℕ → ℝ} {f : ℝ → ℝ} (hf : Series c f) :
    Series (fun n => c (n+1)) (fun x => (f x - c 0) / x) := by
  intro x hx h1
  have h := ((hasSum_nat_add_iff' 1).mpr (hf x hx h1)).div_const x
  simpa only [Finset.sum_range_one, pow_zero, mul_one, pow_succ, ← mul_assoc,
    mul_div_cancel_right₀ _ hx.ne'] using h

theorem constant_le {c d : ℕ → ℝ} {f : ℝ → ℝ} (hc : Series c f) (hd : Series d f)
    (hc0 : ∀ n, 0 ≤ c n) (hd0 : ∀ n, 0 ≤ d n) : c 0 ≤ d 0 := by
  by_contra! h
  let y := (1 / 2 : ℝ)
  have hy : 0 < y := by norm_num [y]
  have hy1 : y < 1 := by norm_num [y]
  let b := (f y - d 0) / y
  have hb : 0 ≤ b := (shift hd y hy hy1).nonneg (fun n => mul_nonneg (hd0 _) (pow_nonneg hy.le n))
  obtain ⟨z, hz, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr h) b
  let x := min z y
  have hx : 0 < x := lt_min hz hy
  have hxy : x ≤ y := min_le_right _ _
  have hx1 := hxy.trans_lt hy1
  have hc' : c 0 ≤ f x := by
    simpa only [pow_zero, mul_one] using le_hasSum (hc x hx hx1) 0
      (fun n _ => mul_nonneg (hc0 _) (pow_nonneg hx.le _))
  have hu : (f x - d 0) / x ≤ b :=
    hasSum_le (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy n) (hd0 _))
      (shift hd x hx hx1) (shift hd y hy hy1)
  have hbx : b * x < c 0 - d 0 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left z y) hb) hsmall
  linarith [(div_le_iff₀ hx).mp hu]

theorem series_unique {c d : ℕ → ℝ} {f : ℝ → ℝ} (hc : Series c f) (hd : Series d f)
    (hc0 : ∀ n, 0 ≤ c n) (hd0 : ∀ n, 0 ≤ d n) (n : ℕ) : c n = d n := by
  induction n generalizing c d f with
  | zero => exact le_antisymm (constant_le hc hd hc0 hd0) (constant_le hd hc hd0 hc0)
  | succ n ih =>
    have e := le_antisymm (constant_le hc hd hc0 hd0) (constant_le hd hc hd0 hc0)
    have ht := shift hc
    rw [e] at ht
    exact ih ht (shift hd) (fun i => hc0 (i+1)) (fun i => hd0 (i+1))

/-- Under the stated product and calibration rules, each level has its prescribed weight. -/
theorem unique_weights {w : ℕ → ℝ} {S : ℝ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hs : ∀ p : ℝ, 0 < p → p ≤ 1 → HasSum (fun n => w n * (1 - p) ^ (n + 1)) (S p))
    (ha : Additive S) (hb : S (1 / 2) = Real.log 2) (n : ℕ) :
    w n = 1 / (n + 1 : ℝ) := by
  have hd : Decreasing S := by
    intro p q hp hpq hq
    exact hasSum_le (fun i => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hpq _) _) (hw i))
      (hs q (hp.trans_le hpq) hq) (hs p hp (hpq.trans hq))
  let f := fun x : ℝ => -Real.log (1 - x) / x
  have h₁ : Series w f := by
    intro x hx hx1
    have hp := sub_pos.mpr hx1
    have hp1 := sub_le_self (1 : ℝ) hx.le
    have h := (hs _ hp hp1).div_const x
    rw [score_log ha hd hb hp hp1] at h
    simpa only [f, sub_sub_cancel, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx.ne'] using h
  have h₂ : Series (fun i => 1 / (i + 1 : ℝ)) f := by
    intro x hx hx1
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |x| < 1 by rwa [abs_of_pos hx])).div_const x
    apply h.congr_fun
    intro i
    rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ hx.ne', div_mul_eq_mul_div, one_mul]
  exact series_unique h₁ h₂ hw (fun _ => by positivity) n

end R2D189.Calibration
