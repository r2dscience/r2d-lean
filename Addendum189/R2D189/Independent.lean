import R2D189.Probes

/-!
# Two independent coordinates

Take the uniform Cartesian product of two binary domains. The two coordinate
readings are independent. Their shared-probe inner product is strictly positive.
Thus the radial and nested identities alone do not enforce orthogonality.
-/

noncomputable section
namespace R2D189.Probes
open Finset
open scoped Classical

variable {Ω A B : Type*}

/-- The simultaneous single-draw test. -/
def avoidBoth (X : Ω → A) (Y : Ω → B) (a b : Ω) : ℝ :=
  (if X b = X a then (0 : ℝ) else 1) * (if Y b = Y a then (0 : ℝ) else 1)

/-- The weighted inner product uses the very same anchors, tuples and levels as the norm. -/
def pairLevel [Fintype Ω] (X : Ω → A) (Y : Ω → B) (n : ℕ) : ℝ :=
  (∑ a, ((∑ v : Fin (n + 1) → Ω, probe X a v * probe Y a v) /
    (Fintype.card Ω : ℝ) ^ (n + 1)) / (n + 1 : ℝ)) / Fintype.card Ω

theorem sum_pair_probe [Fintype Ω] (X : Ω → A) (Y : Ω → B) (a : Ω) (k : ℕ) :
    (∑ v : Fin k → Ω, probe X a v * probe Y a v) = (∑ b, avoidBoth X Y a b) ^ k := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => Ω) (fun _ b => avoidBoth X Y a b)
  rw [prod_const, Finset.card_univ, Fintype.card_fin] at h
  simpa only [probe, avoidBoth, prod_mul_distrib] using h.symm

/-- On the full two-bit product, every anchor has exactly one simultaneous miss. -/
theorem avoid_both_bits (a : Bool × Bool) :
    (∑ b, avoidBoth Prod.fst Prod.snd a b) = 1 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, avoidBoth]

theorem bit_pair_level (n : ℕ) :
    pairLevel (Ω := Bool × Bool) Prod.fst Prod.snd n =
      (1 / 4 : ℝ) ^ (n+1) / (n+1 : ℝ) := by
  unfold pairLevel
  rw [div_pow, one_pow]
  simp only [sum_pair_probe, avoid_both_bits, one_pow, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (2 : ℝ) * 2 = 4 by norm_num, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- The independent bits have shared-probe inner product log(4/3). -/
theorem bit_pair_sum :
    HasSum (pairLevel (Ω := Bool × Bool) Prod.fst Prod.snd) (Real.log (4 / 3)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |(1 / 4 : ℝ)| < 1 by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [← Real.log_inv, show ((1 : ℝ) - 1 / 4)⁻¹ = 4 / 3 by norm_num] at h
  exact h.congr_fun bit_pair_level

theorem independent_not_orthogonal :
    0 < ∑' n, pairLevel (Ω := Bool × Bool) Prod.fst Prod.snd n := by
  rw [bit_pair_sum.tsum_eq]
  exact Real.log_pos (by norm_num)

end R2D189.Probes
