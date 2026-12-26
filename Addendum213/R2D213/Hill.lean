import R2D213.Pairing
import R2D213.Binary
import R2D213.Wallis

/-! # The mechanical calibration is a hypothesis
The fraction α is a count statistic. The equality to a heat coefficient
requires named input equalities. No causal or experimental premise is an axiom.
-/
namespace R2D213.Hill
open Finset Filter
open scoped Real Topology
noncomputable section

def alpha (N : ℕ) (p : ℕ → ℝ) := 1 / ((N : ℝ) * Pairing.D N p 0)
def scaled (N : ℕ) (p : ℕ → ℝ) :=
  (∑ r ∈ Icc (-(N : ℤ)) N, Pairing.D N p r / Pairing.D N p 0) / √(N : ℝ)
def fair (N k : ℕ) : ℝ := (N.choose k : ℝ) / 2^N

theorem interval (N : ℕ) (p : ℕ → ℝ) (d : ℝ) :
    (∑ k ∈ range (N+1), p k * (d * p k)) = d * Pairing.D N p 0 := by
  rw [Pairing.zero, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The unloaded Hill law and the class-resolved displacement hypothesis
are separate inputs. The same normalized r occurs in both. -/
theorem physical {N : ℕ} (p : ℕ → ℝ) (hs : ∑ k ∈ range (N+1), p k = 1)
    {F a d r V : ℝ} (hN : 0 < N) (hF : 0 < F) (hd : 0 < d) (hr : 0 < r)
    (hill : F * d * r = a * V)
    (vel : V = N * r * ∑ k ∈ range (N+1), p k * (d * p k)) :
    a / F = alpha N p := by
  have hz := Pairing.zero_pos N p hs
  rw [interval] at vel
  rw [vel] at hill
  unfold alpha
  rw [div_eq_div_iff hF.ne' (by positivity)]
  apply mul_right_cancel₀ (show d * r ≠ 0 by positivity)
  linear_combination -hill

theorem unscaled {N : ℕ} (hN : 0 < N) (p : ℕ → ℝ)
    (hs : ∑ k ∈ range (N+1), p k = 1) :
    (∑ r ∈ Icc (-(N : ℤ)) N, Pairing.D N p r / Pairing.D N p 0) = N * alpha N p := by
  rw [Pairing.area _ _ hs]
  unfold alpha
  have hz := Pairing.zero_pos N p hs
  field_simp

theorem area {N : ℕ} (hN : 0 < N) (p : ℕ → ℝ)
    (hs : ∑ k ∈ range (N+1), p k = 1) :
    scaled N p = √(N : ℝ) * alpha N p := by
  unfold scaled
  rw [unscaled hN p hs, div_eq_iff (by positivity)]
  rw [mul_right_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg N)]

theorem squared {N : ℕ} (hN : 0 < N) (p : ℕ → ℝ)
    (hs : ∑ k ∈ range (N+1), p k = 1) :
    (scaled N p)^2 = N * (alpha N p)^2 := by
  rw [area hN p hs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

theorem fair_sum (N : ℕ) : ∑ k ∈ range (N+1), fair N k = 1 := by
  unfold fair
  rw [← Finset.sum_div, ← Nat.cast_sum, Binary.total]
  push_cast
  exact div_self (by positivity)

/-- Exact normalized diagonal, with the complement taken in the first copy
so that the signed difference is the second label minus the first. -/
theorem fair_bin (N m : ℕ) :
    Pairing.D N (fair N) ((m : ℤ) - N) = (Nat.choose (2*N) m : ℝ) / 4^N := by
  rw [← Binary.paired_eq_choose]
  unfold Binary.paired Pairing.D Pairing.bin
  rw [Finset.sum_comm (f := fun (i j : ℕ) => if (j : ℤ) - i = (m : ℤ) - N
      then fair N i * fair N j else 0)]
  push_cast
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have h := Binary.shift (show j ≤ N from Nat.le_of_lt_succ (mem_range.mp hj)) i m
  simp only [← h]
  split
  · unfold fair
    rw [div_mul_div_comm, ← mul_pow]
    norm_num [mul_comm]
  · simp

theorem balanced (N : ℕ) :
    Pairing.D N (fair N) 0 = (Nat.choose (2*N) N : ℝ) / 4^N := by
  simpa using fair_bin N N

theorem balanced_alpha (N : ℕ) :
    alpha N (fair N) = (4:ℝ)^N / (N * (Nat.choose (2*N) N : ℝ)) := by
  rw [alpha, balanced, ← mul_div_assoc, div_div_eq_mul_div, one_mul]

theorem balanced_upper {N : ℕ} (hN : 0 < N) :
    (N:ℝ) * (alpha N (fair N))^2 = Wallis.upper N := by
  have hc : 0 < (Nat.choose (2*N) N : ℝ) := by
    exact_mod_cast Nat.choose_pos (show N ≤ 2*N by omega)
  rw [balanced_alpha, Wallis.upper, div_pow, mul_pow, pow_right_comm]
  norm_num
  field_simp
  ring

theorem balanced_bounds {N : ℕ} (hN : 0 < N) :
    let y := (N:ℝ) * (alpha N (fair N))^2
    y * (1 - 1 / (4 * (N:ℝ))) < π ∧ π < y := by
  dsimp
  rw [balanced_upper hN]
  exact Wallis.strict_bounds hN

theorem balanced_limit :
    Tendsto (fun N : ℕ => (N:ℝ) * (alpha N (fair N))^2) atTop (𝓝 π) := by
  apply Wallis.upper_tendsto.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (balanced_upper hn).symm

/-- A family of balanced comparisons. The hypotheses need hold only
eventually. No claim is made that such a physical family exists. -/
theorem muscle_prediction (a F d r V : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      0 < F n ∧ 0 < d n ∧ 0 < r n ∧ F n * d n * r n = a n * V n ∧
      V n = n * r n * ∑ k ∈ range (n+1), fair n k * (d n * fair n k)) :
    Tendsto (fun n : ℕ => (n:ℝ) * (a n / F n)^2) atTop (𝓝 π) := by
  apply balanced_limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), h] with n hn he
  obtain ⟨hf,hd,hr,hh,hv⟩ := he
  rw [physical _ (fair_sum n) hn hf hd hr hh hv]

example : alpha 4 (fair 4) = 32/35 := by norm_num [balanced_alpha, Nat.choose]
example : 4 * (alpha 4 (fair 4))^2 = 4096/1225 := by norm_num [balanced_alpha, Nat.choose]
end
end R2D213.Hill
