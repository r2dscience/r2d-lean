import R2D213.Arc

/-!
# Recovering a binary reference at finite N

At fixed positive N the coefficient determines the bias up to a single
exchange of labels.  The proof uses finite binomial sums at both endpoints.
It imposes no such identification on a general occupancy profile.
-/

namespace R2D213.Recovery
open Finset Thinning Arc
noncomputable section

/-- Weighted average of a sequence after N binary comparisons. -/
def average (N : ℕ) (f : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (N + 1), weight N p j * f j

/-- Pascal's split on the last place, including the top edge. -/
theorem weight_step (N : ℕ) (p : ℝ) {k : ℕ} (hk : k ≤ N) :
    weight (N + 1) p (k + 1) =
      p * weight N p k + (1 - p) * weight N p (k + 1) := by
  rcases hk.eq_or_lt with rfl | h
  · simp [weight, pow_succ, mul_comm]
  · unfold weight
    rw [Nat.choose_succ_succ', Nat.cast_add, show N + 1 - (k + 1) = N - k by omega,
      show N - k = N - (k + 1) + 1 by omega, pow_succ, pow_succ]
    ring

/-- The last comparison either keeps the class or advances it by one. -/
theorem average_step (N : ℕ) (f : ℕ → ℝ) (p : ℝ) :
    average (N + 1) f p =
      (1 - p) * average N f p + p * average N (fun j => f (j + 1)) p := by
  have tail : (∑ k ∈ range (N + 1), weight N p (k + 1) * f (k + 1)) +
      weight N p 0 * f 0 = average N f p := by
    rw [← sum_range_succ' (fun k => weight N p k * f k), sum_range_succ]
    simp [weight, average]
  have rows : (∑ k ∈ range (N + 1), weight (N + 1) p (k + 1) * f (k + 1)) =
      p * average N (fun j => f (j + 1)) p +
      (1 - p) * ∑ k ∈ range (N + 1), weight N p (k + 1) * f (k + 1) := by
    rw [average, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun k hk => ?_)
    rw [weight_step N p (Nat.le_of_lt_succ (mem_range.mp hk))]
    ring
  have head : weight (N + 1) p 0 = (1 - p) * weight N p 0 := by
    simp [weight, pow_succ, mul_comm]
  rw [average, sum_range_succ', rows, head, ← tail]
  ring

/-- At p < 1 even the empty class has positive weight. -/
theorem shift_lt (N : ℕ) {f : ℕ → ℝ} (hf : ∀ j, f (j + 1) < f j)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    average N (fun j => f (j + 1)) p < average N f p := by
  refine sum_lt_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (hf k).le (weight_nonneg N hp hp'.le k)) ?_
  have h0 : 0 < weight N p 0 := by
    simpa [weight] using pow_pos (sub_pos.mpr hp') N
  exact ⟨0, by simp, mul_lt_mul_of_pos_left (hf 0) h0⟩

/-- First change the probability of the last mark, then that of the
preceding N marks. Only the first comparison needs strictness. -/
theorem average_lt (N : ℕ) {f : ℕ → ℝ} (hf : ∀ j, f (j + 1) < f j)
    {p u : ℝ} (hp : 0 ≤ p) (hu : u ≤ 1) (h : p < u) :
    average (N + 1) f u < average (N + 1) f p := by
  induction N generalizing f with
  | zero =>
    rw [average_step, average_step]
    have key := shift_lt 0 hf hp (lt_of_lt_of_le h hu)
    have hz (g : ℕ → ℝ) (x : ℝ) : average 0 g x = g 0 := by simp [average, weight]
    simp only [hz] at key ⊢
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr key)]
  | succ N ih =>
    rw [average_step (N + 1), average_step (N + 1)]
    have h0 := (ih hf).le
    have h1 := (ih (f := fun j => f (j + 1)) (fun j => hf (j + 1))).le
    refine lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left h1 (hp.trans h.le))) ?_
    have key := shift_lt (N + 1) hf hp (lt_of_lt_of_le h hu)
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr key)]

/-- Each extra balanced place strictly reduces agreement. -/
theorem center_step_lt (j : ℕ) : Bounds.c (j + 1) < Bounds.c j := by
  have pos := Bounds.c_pos j
  have term : 0 < Bounds.c j / (2 * ((j : ℝ) + 1)) := by positivity
  linarith [Bounds.c_step j]

/-- A finite mixture of central coefficients strictly decreases with t. -/
theorem strict_mixture {N : ℕ} (hn : 0 < N) :
    StrictAntiOn (fun p => ∑ j ∈ range (N + 1), weight N p j * Bounds.c j)
      (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro p hp u hu h
  exact average_lt M center_step_lt hp.1 hu.2 h

theorem t_mem {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) : t q ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hq'), t_le q⟩

/-- Equality of the biased agreements fixes the mixture parameter. -/
theorem agreement_iff {N : ℕ} (hn : 0 < N) {q r : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    agreement N q = agreement N r ↔ t q = t r := by
  rw [mixture, mixture]
  exact ⟨(strict_mixture hn).injOn (t_mem hq hq') (t_mem hr hr'), fun e => by rw [e]⟩

/-- The two roots exchange the roles of occupied and empty. -/
theorem t_iff (q r : ℝ) : t q = t r ↔ q = r ∨ q = 1 - r := by
  unfold t
  constructor
  · intro h
    have hprod : (q - r) * (q - (1 - r)) = 0 := by nlinarith
    exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (h | h) <;> rw [h]
    ring

/-- At fixed positive N the coefficient determines the bias up to reflection.
Both endpoints and the balanced reference are included. -/
theorem response_iff {N : ℕ} (hn : 0 < N) {q r : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    response N q = response N r ↔ q = r ∨ q = 1 - r := by
  have hq0 : 0 < agreement N q := Pairing.zero_pos N _ (weight_sum N q)
  have hr0 : 0 < agreement N r := Pairing.zero_pos N _ (weight_sum N r)
  change 1 / ((N : ℝ) * agreement N q) = 1 / ((N : ℝ) * agreement N r) ↔ _
  rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul, eq_comm,
    mul_right_inj' (by positivity : (N : ℝ) ≠ 0), agreement_iff hn hq hq' hr hr', t_iff]

example : response 2 (1/4) = response 2 (3/4) := by
  rw [response_iff (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : response 4 0 ≠ response 4 (1/2) := by
  rw [Ne, response_iff (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end
end R2D213.Recovery
