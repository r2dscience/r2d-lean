import R2D207.Histories
import Mathlib.Data.Real.Pi.Wallis

/-!
# Repeated tags and independent comparisons

The finite Wallis identity, ratio step and limit proof below adapt
R2D206.Multiplicity.wallis_identity, ratio_step and coefficient_limit.
The lower increment adapts R2D206.Bounds.lower_step. Source revision:
https://github.com/r2dscience/r2d-lean/tree/fdf055673c3148617b3a37a3c8f613e6e07d1465/Addendum206/R2D206

Here the coefficient is built directly from collisions in the image
of the history map. Every result about this coefficient with r > 0
therefore applies to each peer count N = r + 2 at least three.
-/
namespace R2D207.Limit
open R2D207.Histories Finset Filter
open scoped Real Topology
set_option autoImplicit false

/-- All k tags repeat the same fixed binary reading. -/
def tag (k : ℕ) (b : Bool) : Word k := if b then univ else ∅

def tagged (k : ℕ) : Finset (Word k) := univ.image (tag k)

theorem tagged_count (k : ℕ) (hk : 0 < k) : (tagged k).card = 2 := by
  have ne : (∅ : Word k) ≠ univ := by
    intro e
    have h : (⟨0,hk⟩ : Fin k) ∈ (∅ : Word k) := e.symm ▸ mem_univ _
    simp at h
  have hi : Function.Injective (tag k) := by
    intro x y
    cases x <;> cases y <;> simp [tag, ne, ne.symm]
  rw [tagged,card_image_of_injective _ hi,card_univ,Fintype.card_bool]

theorem tags_vs_words (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) :
    (tagged k).card < (words r k).card := by
  rw [tagged_count k (by omega),word_count r k hr]
  simpa using Nat.pow_lt_pow_right (a := 2) (m := 1) (n := k) (by decide) hk

theorem wallis_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    coefficient r k = (2 + 1 / (k : ℝ)) * Real.Wallis.W k := by
  have hc : ((2*k).choose k : ℝ) * k.factorial * k.factorial =
      (Nat.factorial (2*k) : ℝ) := by
    have e := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
    rw [show 2*k-k = k by omega] at e
    exact_mod_cast e
  have hp : 0 < ((2*k).choose k : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n := 2*k) (k := k) (by omega))
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [coefficient_formula r k hr, Real.Wallis.W_eq_factorial_ratio, ← hc, pow_mul]
  norm_num
  field_simp
  ring

theorem ratio_step (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    coefficient r (k+1) = coefficient r k * (1 - 1 / (2*(k : ℝ)+1)^2) := by
  rw [wallis_identity r k hr hk,wallis_identity r (k+1) hr (by omega),Real.Wallis.W_succ]
  push_cast
  field_simp
  ring

theorem coefficient_limit (r : ℕ) (hr : 0 < r) :
    Tendsto (coefficient r) atTop (𝓝 π) := by
  have t := (tendsto_const_nhds (x := (2 : ℝ)) |>.add
    tendsto_one_div_atTop_nhds_zero_nat).mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [show ((2:ℝ)+0)*(π/2) = π by ring] at t
  exact t.congr' <| (eventually_gt_atTop 0).mono fun k hk => (wallis_identity r k hr hk).symm

noncomputable def lower (r k : ℕ) : ℝ :=
  coefficient r k * (1 - 1 / (4*(k : ℝ)))

theorem lower_step (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    lower r (k+1) - lower r k = coefficient r k / (4*(k:ℝ)*(2*k+1)^2) := by
  rw [lower,lower,ratio_step r k hr hk]
  push_cast
  field_simp
  ring

theorem lower_limit (r : ℕ) (hr : 0 < r) : Tendsto (lower r) atTop (𝓝 π) := by
  have t := (coefficient_limit r hr).mul
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_one_div_atTop_nhds_zero_nat.div_const 4))
  rw [zero_div,sub_zero,mul_one] at t
  exact t.congr' <| Eventually.of_forall fun k => by
    rw [lower,div_div,mul_comm (k : ℝ) 4]

theorem nested (r : ℕ) (hr : 0 < r) {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    lower r k ≤ lower r n ∧ coefficient r n ≤ coefficient r k := by
  induction n, hkn using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ n hn ih =>
    have hn' := hk.trans_le hn
    have hp : 0 < coefficient r n := by
      rw [wallis_identity r n hr hn']
      exact mul_pos (by positivity) (Real.Wallis.W_pos n)
    constructor
    · apply ih.1.trans
      rw [← sub_nonneg, lower_step r n hr hn']
      positivity
    · apply le_trans _ ih.2
      rw [ratio_step r n hr hn']
      exact mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity))

theorem pi_bounds (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    lower r k ≤ π ∧ π ≤ coefficient r k :=
  ⟨ge_of_tendsto (lower_limit r hr) <|
    (eventually_ge_atTop k).mono fun _ hn => (nested r hr hk hn).1,
   le_of_tendsto (coefficient_limit r hr) <|
    (eventually_ge_atTop k).mono fun _ hn => (nested r hr hk hn).2⟩

end R2D207.Limit
