import R2D213.Arc

/-! # A change of the interval rule and the endpoint tests
These comparisons isolate assumptions that a normalized histogram cannot supply.
-/
namespace R2D213.Controls
open Finset Thinning
open scoped Real
noncomputable section

theorem uniform_interval {N : ℕ} (p : ℕ → ℝ) (hs : ∑ k ∈ range (N+1), p k = 1)
    (d : ℝ) : (∑ k ∈ range (N+1), p k * (d / N)) = d / N := by
  rw [← Finset.sum_mul, hs, one_mul]

theorem uniform_hill {N : ℕ} (p : ℕ → ℝ) (hs : ∑ k ∈ range (N+1), p k = 1)
    {F a d r V : ℝ} (hN : 0 < N) (hF : 0 < F) (hd : 0 < d) (hr : 0 < r)
    (hill : F * d * r = a * V)
    (vel : V = N * r * ∑ k ∈ range (N+1), p k * (d / N)) :
    a / F = 1 := by
  rw [uniform_interval p hs] at vel
  have hv : V = d * r := by rw [vel]; field_simp; ring
  rw [hv, mul_assoc] at hill
  rw [(mul_right_cancel₀ (mul_pos hd hr).ne' hill).symm, div_self hF.ne']

theorem endpoint (N : ℕ) : Arc.agreement N 0 = 1 ∧ Arc.agreement N 1 = 1 := by
  have h : Arc.agreement N 0 = 1 := by
    rw [Arc.agreement, Pairing.zero, sum_eq_single_of_mem 0 (by simp)]
    · simp [weight]
    · intro i _ hi
      simp [weight, zero_pow hi]
  exact ⟨h, by simpa using (Arc.mirror N 0).trans h⟩

theorem endpoint_response (N : ℕ) : Arc.response N 0 = 1 / (N:ℝ) ∧
    Arc.response N 1 = 1 / (N:ℝ) := by
  change 1 / ((N:ℝ) * Arc.agreement N 0) = _ ∧ 1 / ((N:ℝ) * Arc.agreement N 1) = _
  rw [(endpoint N).1, (endpoint N).2, mul_one]
  exact ⟨rfl,rfl⟩

theorem balanced_reference (N : ℕ) : Arc.response N (1/2) = Hill.alpha N (Hill.fair N) := by
  unfold Arc.response Hill.alpha
  rw [Pairing.zero, Pairing.zero]
  apply congrArg (fun x : ℝ => 1 / ((N:ℝ) * x))
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
  have hw : weight N (1/2) i = Hill.fair N i := by
    unfold weight Hill.fair
    rw [show (1:ℝ)-1/2=1/2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hi', div_pow,
      one_pow, mul_one_div]
  rw [hw]

/-- The two endpoint ratios are the central agreement weight. -/
theorem edge_ratio {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : q = 0 ∨ q = 1) :
    Arc.ratio N q = Bounds.c N := by
  have hq' : Arc.response N q = 1 / (N:ℝ) := by
    rcases hq with rfl|rfl
    · exact (endpoint_response N).1
    · exact (endpoint_response N).2
  have hc : 0 < (Nat.choose (2*N) N : ℝ) := by
    exact_mod_cast Nat.choose_pos (show N ≤ 2*N by omega)
  rw [Arc.ratio, hq', balanced_reference, Hill.balanced_alpha, Bounds.c]
  field_simp

open Filter
open scoped Topology

theorem edge_limit {q : ℝ} (hq : q = 0 ∨ q = 1) :
    Tendsto (fun n => Arc.ratio n q) atTop (𝓝 0) := by
  have ht := Arc.agreement_limit (q := 1/2) (by norm_num) (by norm_num)
  have hz : Tendsto (fun n : ℕ => √(1 / (n:ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h.sqrt
  have lim := hz.mul ht
  rw [zero_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, ← mul_assoc,
    one_div_mul_cancel (by positivity), one_mul, edge_ratio hn hq]
  rw [Arc.mixture, show Arc.t (1/2) = 1 by norm_num [Arc.t],
      sum_eq_single_of_mem n (by simp)]
  · simp [weight]
  · intro j hj h
    have hj' := mem_range.mp hj
    simp [weight, zero_pow (show n-j ≠ 0 by omega)]

example : Arc.response 4 (1/2) ≠ 1 := by norm_num [balanced_reference, Hill.balanced_alpha, Nat.choose]
example : Arc.response 4 0 = 1/4 := by norm_num [(endpoint_response 4).1]
end
end R2D213.Controls
