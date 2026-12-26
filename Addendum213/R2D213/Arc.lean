import R2D213.Hill
import R2D213.Bounds
import R2D213.Thinning

/-! # Shape from exact biased agreements
All limits use counting weights at a *fixed* reference bias. No limit theorem
for a normal density or uniformity near a moving endpoint is assumed.
-/
namespace R2D213.Arc
open Finset Filter Thinning
open scoped Topology Real
noncomputable section

def t (q : ℝ) := 4*q*(1-q)
def agreement (N : ℕ) (q : ℝ) := Pairing.D N (weight N q) 0
def response (N : ℕ) (q : ℝ) := Hill.alpha N (weight N q)
def ratio (N : ℕ) (q : ℝ) := response N q / response N (1/2)

theorem t_pos {q : ℝ} (h : 0 < q) (h' : q < 1) : 0 < t q :=
  mul_pos (by positivity) (sub_pos.mpr h')

theorem complement (q : ℝ) : (2*q-1)^2 + t q = 1 := by unfold t; ring
theorem t_le (q : ℝ) : t q ≤ 1 := by nlinarith [complement q]

theorem mixture (N : ℕ) (q : ℝ) :
    agreement N q = ∑ j ∈ range (N+1), weight N (t q) j * Bounds.c j := by
  rw [agreement, Pairing.zero]
  exact thinning N q

theorem mirror (N : ℕ) (q : ℝ) : agreement N (1-q) = agreement N q := by
  rw [mixture, mixture, show t (1-q) = t q by unfold t; ring]

theorem plus_one (N : ℕ) (p : ℝ) :
    ∑ j ∈ range (N+1), weight N p j * ((j:ℝ)+1) = N*p+1 := by
  simp_rw [mul_add, mul_one, mul_comm (weight N p _) (_ : ℝ)]
  rw [sum_add_distrib, mean, weight_sum]

theorem reciprocal_bound {N : ℕ} (hn : 0 < N) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (∑ j ∈ range (N+1), weight N p j / ((j:ℝ)+1)) ≤ 1 / ((N:ℝ)*p) := by
  have h : 0 ≤ (1-p)^(N+1) := pow_nonneg (sub_nonneg.mpr hp') _
  calc
    _ ≤ 1 / (((N:ℝ)+1)*p) := by
      rw [le_div_iff₀ (by positivity), mul_comm, reciprocal]
      exact sub_le_self _ h
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le

theorem envelope {N : ℕ} (hn : 0 < N) {q : ℝ} (h : 0 < q) (h' : q < 1) :
    1 / √(π * (N * t q + 1)) ≤ agreement N q ∧
    agreement N q ≤ 1 / √(π * (N * t q)) + 1 / (2 * (N * t q)) := by
  have ht := t_pos h h'
  rw [mixture]
  exact Bounds.weighted (by positivity)
    (fun i _ => weight_nonneg N ht.le (t_le q) i)
    (weight_sum N _) (plus_one N _) (reciprocal_bound hn ht (t_le q))

theorem scaled_bounds {N : ℕ} (hn : 0 < N) {q : ℝ} (h : 0 < q) (h' : q < 1) :
    1 / √(π * (t q + 1 / (N:ℝ))) ≤ √(N:ℝ) * agreement N q ∧
    √(N:ℝ) * agreement N q ≤ 1 / √(π * t q) + √(1 / (N:ℝ)) / (2 * t q) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have ht := t_pos h h'
  have hp := Real.pi_pos
  have hnz := Real.sqrt_pos.mpr hn'
  obtain ⟨hl,hu⟩ := envelope hn h h'
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hnz.le)
    rw [show π * (t q + 1 / (N:ℝ)) = π * (N * t q + 1) / N by field_simp; ring_nf; simp,
      Real.sqrt_div (by positivity)]
    field_simp
  · refine le_trans (mul_le_mul_of_nonneg_left hu hnz.le) (le_of_eq ?_)
    rw [show π * (N * t q) = (N:ℝ) * (π * t q) by ring, Real.sqrt_mul hn'.le,
        Real.sqrt_div (by norm_num), Real.sqrt_one, mul_add]
    congr 1
    · field_simp
    · field_simp
      nlinarith [Real.sq_sqrt hn'.le]

theorem agreement_limit {q : ℝ} (h : 0 < q) (h' : q < 1) :
    Tendsto (fun N : ℕ => √(N:ℝ) * agreement N q) atTop (𝓝 (1 / √(π * t q))) := by
  have ht := t_pos h h'
  have hp := Real.pi_pos
  have hz : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (tendsto_const_nhds (x := (1:ℝ))).div
    (((hz.const_add (t q)).const_mul π).sqrt) (by simp; positivity)
  have hi := (hz.sqrt.div_const (2*t q)).const_add (1 / √(π*t q))
  simp only [add_zero, Real.sqrt_zero, zero_div] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (scaled_bounds hn h h').1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (scaled_bounds hn h h').2

theorem response_limit {q : ℝ} (h : 0 < q) (h' : q < 1) :
    Tendsto (fun N : ℕ => √(N:ℝ) * response N q) atTop (𝓝 (√(π * t q))) := by
  have ht := t_pos h h'
  have hp := Real.pi_pos
  have lim := (agreement_limit h h').inv₀ (by positivity)
  rw [one_div, inv_inv] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp' : 0 < agreement n q := Pairing.zero_pos n _ (weight_sum n q)
  change (√(n:ℝ) * agreement n q)⁻¹ = √(n:ℝ) * (1 / ((n:ℝ) * agreement n q))
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem square_limit {q : ℝ} (h : 0 < q) (h' : q < 1) :
    Tendsto (fun N : ℕ => (N:ℝ) * (response N q)^2) atTop (𝓝 (π * t q)) := by
  have ht := t_pos h h'
  have hp := Real.pi_pos
  have lim := (response_limit h h').pow 2
  rw [Real.sq_sqrt (by positivity)] at lim
  apply lim.congr
  intro n
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem ratio_limit {q : ℝ} (h : 0 < q) (h' : q < 1) :
    Tendsto (fun N => ratio N q) atTop (𝓝 (√(t q))) := by
  have ht := t_pos h h'
  have hp := Real.pi_pos
  have hb := response_limit (q := 1/2) (by norm_num) (by norm_num)
  rw [show t (1/2) = 1 by norm_num [t], mul_one] at hb
  have lim := (response_limit h h').div hb (by positivity)
  rw [Real.sqrt_mul hp.le, mul_comm, mul_div_cancel_right₀ _ (by positivity)] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact mul_div_mul_left _ _ (by positivity : √(n:ℝ) ≠ 0)

theorem semicircle {q : ℝ} (h : 0 < q) (h' : q < 1) :
    Tendsto (fun N => (2*q-1)^2 + (ratio N q)^2) atTop (𝓝 1) := by
  have lim := ((ratio_limit h h').pow 2).const_add ((2*q-1)^2)
  rw [Real.sq_sqrt (t_pos h h').le, complement] at lim
  exact lim

example : t (1/4) = 3/4 := by norm_num [t]
example : Tendsto (fun N => (ratio N (1/4))^2) atTop (𝓝 (3/4)) := by
  have lim := (ratio_limit (q := 1/4) (by norm_num) (by norm_num)).pow 2
  rw [Real.sq_sqrt (by norm_num [t]), show t (1/4) = 3/4 by norm_num [t]] at lim
  exact lim
end
end R2D213.Arc
