import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Tactic

/-!
# R²D Addendum 198: π before radius
Finite count, Wallis limit, threshold-measure coefficients, redistribution,
quadratic pairing, and conditional shell–area recurrence.
The count-to-continuum threshold convergence argument in the manuscript
is not represented by a Lean theorem. No physical calibration is an axiom.
-/

open scoped BigOperators Real Topology Nat
open Finset Filter
namespace R2D198

section Native
def peak (m : ℕ) : ℕ := (2 * m).choose m

theorem native_fiber_card (m i : ℕ) :
    ((univ : Finset (Fin (2*m))).powersetCard i).card = (2*m).choose i := by
  simp [Finset.card_powersetCard]

theorem total_native (m : ℕ) :
    (∑ i ∈ range (2 * m + 1), (2 * m).choose i) = 4 ^ m := by
  rw [Nat.sum_range_choose, pow_mul]
  norm_num

theorem peak_pos (m : ℕ) : 0 < peak m := by
  unfold peak
  apply Nat.choose_pos
  omega

theorem peak_factorial_nat (m : ℕ) :
    peak m * m ! ^ 2 = (2 * m)! := by
  have hh : m ≤ 2 * m := by omega
  have h := Nat.choose_mul_factorial_mul_factorial hh
  rw [show 2 * m - m = m by omega] at h
  simpa [peak, pow_two, mul_assoc] using h

theorem peak_factorial_real (m : ℕ) :
    (peak m : ℝ) * (m ! : ℝ) ^ 2 = ((2 * m)! : ℝ) := by
  exact_mod_cast peak_factorial_nat m

theorem adjacent_multiplicity (m k : ℕ) :
    (2 * m).choose (k + 1) * (k + 1) = (2 * m).choose k * (2 * m - k) :=
  Nat.choose_succ_right_eq (2 * m) k

theorem product_read_count {α β : Type*} [Fintype α] [Fintype β] :
    Fintype.card (α × β) = Fintype.card α * Fintype.card β :=
  Fintype.card_prod α β

theorem conditional_count {α : Type*} [Fintype α] (w : α → ℕ) :
    Fintype.card (Σ a : α, Fin (w a)) = ∑ a, w a := by
  simp

/-- A finite threshold owner. Indices label readings, not preexisting positions. -/
def admitted {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℕ) (den peakProd : ℕ) : Finset α :=
  univ.filter fun a => peakProd ≤ den * w a

theorem admitted_iff {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℕ) (den peakProd : ℕ) (a : α) :
    a ∈ admitted w den peakProd ↔ peakProd ≤ den * w a := by
  simp [admitted]

theorem label_count_le_native_mass {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℕ) (h : ∀ a ∈ S, 1 ≤ w a) :
    S.card ≤ ∑ a ∈ S, w a := by
  calc
    S.card = ∑ _a ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ a ∈ S, w a := sum_le_sum h

theorem nested_threshold {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℕ) (p d e : ℕ) (h : d ≤ e) :
    admitted w d p ⊆ admitted w e p := by
  intro a ha
  rw [admitted_iff] at ha ⊢
  exact ha.trans (Nat.mul_le_mul_right _ h)

theorem log_product_deficit (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) :
    Real.log ((p * q) / (x * y)) =
      Real.log (p / x) + Real.log (q / y) := by
  rw [mul_div_mul_comm, Real.log_mul (div_pos hp hx).ne' (div_pos hq hy).ne']

theorem log_step_lower (m j : ℝ) (hm : 0 < m) (hj : 1 ≤ j) (hjm : j ≤ m) :
    (2 * j - 1) / (2 * m) ≤ Real.log ((m + j) / (m - j + 1)) := by
  have hp : 0 < m + j := by linarith
  have hq : 0 < m - j + 1 := by linarith
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hq)
  have he : 1 - ((m + j) / (m - j + 1))⁻¹ = (2*j-1)/(m+j) := by
    field_simp
    ring
  rw [he] at h
  apply le_trans _ h
  exact div_le_div_of_nonneg_left (by linarith) hp (by linarith)

theorem odd_sum (k : ℕ) : (∑ j ∈ range k, (2 * (j : ℝ) + 1)) = (k : ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem logarithmic_tail_bound (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    (k : ℝ)^2 / (2*m) ≤
      ∑ j ∈ range k, Real.log (((m : ℝ) + (j : ℝ) + 1) / ((m : ℝ) - j)) := by
  rw [← odd_sum, sum_div]
  apply sum_le_sum
  intro j hj
  have h : j + 1 ≤ m := (Nat.succ_le_of_lt (mem_range.mp hj)).trans hk
  have hh := log_step_lower (m : ℝ) ((j : ℝ)+1) (by exact_mod_cast hm) (by linarith [show (0:ℝ) ≤ j by positivity])
    (by exact_mod_cast h)
  convert hh using 2 <;> ring

theorem binomial_ratio_step (m k : ℕ) (hk : k < m) :
    ((2*m).choose (m+k) : ℝ) / ((2*m).choose (m+k+1) : ℝ) =
      ((m:ℝ)+k+1)/((m:ℝ)-k) := by
  have h1 : 0 < (2*m).choose (m+k+1) := Nat.choose_pos (by omega)
  have h1r : (0:ℝ) < ((2*m).choose (m+k+1):ℝ) := by exact_mod_cast h1
  have h2 : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  apply (div_eq_div_iff h1r.ne' h2.ne').2
  have h := adjacent_multiplicity m (m+k)
  rw [show 2*m-(m+k)=m-k by omega] at h
  have hr : ((2*m).choose (m+k+1):ℝ)*((m:ℝ)+k+1) =
      ((2*m).choose (m+k):ℝ)*((m:ℝ)-k) := by
    have hr0 := congrArg (fun n : ℕ => (n:ℝ)) h
    push_cast [Nat.cast_sub (Nat.le_of_lt hk)] at hr0
    exact hr0
  linarith

theorem binomial_log_telescope (m k : ℕ) (hk : k ≤ m) :
    Real.log ((peak m:ℝ)/((2*m).choose (m+k):ℝ)) =
      ∑ j ∈ range k, Real.log (((m:ℝ)+j+1)/((m:ℝ)-j)) := by
  induction k with
  | zero => simp [peak, Real.log_div_self]
  | succ k ih =>
    have hk' : k < m := by omega
    rw [sum_range_succ, ← ih (by omega), ← binomial_ratio_step m k hk']
    have hp : (peak m:ℝ) ≠ 0 := by exact_mod_cast (peak_pos m).ne'
    have h1 : ((2*m).choose (m+k):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m+k ≤ 2*m by omega)).ne'
    have h2 : ((2*m).choose (m+k+1):ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show m+k+1 ≤ 2*m by omega)).ne'
    rw [← Nat.add_assoc, Real.log_div hp h2, Real.log_div hp h1, Real.log_div h1 h2]
    ring

theorem native_log_tail (m k : ℕ) (hm : 0 < m) (hk : k ≤ m) :
    (k:ℝ)^2/(2*m) ≤ Real.log ((peak m:ℝ)/((2*m).choose (m+k):ℝ)) := by
  rw [binomial_log_telescope m k hk]
  exact logarithmic_tail_bound m k hm hk

noncomputable def squaredArea (m : ℕ) : ℝ := 16 ^ m / ((m : ℝ) * (peak m : ℝ)^2)

theorem wallis_identity (m : ℕ) (hm : 0 < m) :
    squaredArea m = (2 + 1/(m : ℝ)) * Real.Wallis.W m := by
  unfold squaredArea
  rw [Real.Wallis.W_eq_factorial_ratio, show (2:ℝ)^(4*m) = 16^m by rw [pow_mul]; norm_num]
  rw [← peak_factorial_real m]
  have hpk : (peak m : ℝ) ≠ 0 := by exact_mod_cast (peak_pos m).ne'
  have hf : (m ! : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

theorem count_pi_limit : Tendsto squaredArea atTop (𝓝 Real.pi) := by
  have h1 : Tendsto (fun m : ℕ => (2 : ℝ) + 1/(m : ℝ)) atTop (𝓝 2) := by
    simpa [one_div] using tendsto_inverse_atTop_nhds_zero_nat.const_add (2 : ℝ)
  have h2 := h1.mul Real.Wallis.tendsto_W_nhds_pi_div_two
  rw [show (2:ℝ) * (Real.pi/2) = Real.pi by ring] at h2
  apply (tendsto_congr' ?_).mpr h2
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  exact wallis_identity m hm

noncomputable def peakArea (m : ℕ) : ℝ := 4^m / (Real.sqrt (m : ℝ) * (peak m : ℝ))

theorem peakArea_nonneg (m : ℕ) : 0 ≤ peakArea m := by unfold peakArea; positivity

theorem peakArea_squared (m : ℕ) : peakArea m ^ 2 = squaredArea m := by
  unfold peakArea squaredArea
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

theorem peakArea_sqrt_pi_limit : Tendsto peakArea atTop (𝓝 (Real.sqrt Real.pi)) := by
  have h := (Real.continuous_sqrt.tendsto Real.pi).comp count_pi_limit
  apply (tendsto_congr' ?_).mpr h
  filter_upwards with m
  change peakArea m = Real.sqrt (squaredArea m)
  rw [← peakArea_squared, Real.sqrt_sq (peakArea_nonneg m)]
end Native

section Threshold
/-- Coefficient selected by the gamma moment equation, conditional on the
    continuum product/layer-integral comparison. -/
noncomputable def coeff (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi)^d / Real.Gamma (1 + (d : ℝ)/2)

theorem gamma_layer_integral (d : ℕ) :
    (∫ s in Set.Ioi (0:ℝ), Real.exp (-s)*s^((d:ℝ)/2)) =
      Real.Gamma (1+(d:ℝ)/2) := by
  rw [Real.Gamma_eq_integral (by positivity : 0 < 1+(d:ℝ)/2)]
  rw [show 1+(d:ℝ)/2-1=(d:ℝ)/2 by ring]

theorem gaussian_integral_matches_count :
    (∫ x:ℝ, Real.exp (-x^2)) = Real.sqrt Real.pi := by
  simpa using integral_gaussian 1

theorem coefficient_selected (d : ℕ) (c : ℝ)
    (hG : Real.Gamma (1+(d:ℝ)/2) ≠ 0)
    (h : c * Real.Gamma (1+(d:ℝ)/2) = (Real.sqrt Real.pi)^d) :
    c = coeff d := by
  exact (eq_div_iff hG).mpr h

theorem gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2:ℝ)=1+1 by norm_num, Real.Gamma_add_one (s := 1) one_ne_zero, Real.Gamma_one]
  norm_num

theorem gamma_five_halves : Real.Gamma (5/2) = (3/4) * Real.sqrt Real.pi := by
  rw [show (5:ℝ)/2=3/2+1 by ring, Real.Gamma_add_one (by norm_num)]
  rw [show (3:ℝ)/2=1/2+1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem disk_coefficient : coeff 2 = Real.pi := by
  unfold coeff
  rw [show (1:ℝ)+(2:ℕ)/2=2 by norm_num, gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]

theorem ball3_coefficient : coeff 3 = 4 * Real.pi / 3 := by
  unfold coeff
  rw [show (1:ℝ)+(3:ℕ)/2=5/2 by norm_num, gamma_five_halves]
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs := Real.sq_sqrt Real.pi_pos.le
  rw [pow_succ, hs]
  field_simp
  ring

theorem disk_shell (r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.pi*x^2) (2*Real.pi*r) r := by
  convert ((hasDerivAt_id r).pow 2).const_mul Real.pi using 1
  simp [id]
  ring

theorem sphere_shell (r : ℝ) :
    HasDerivAt (fun x : ℝ => (4*Real.pi/3)*x^3) (4*Real.pi*r^2) r := by
  convert ((hasDerivAt_id r).pow 3).const_mul (4*Real.pi/3) using 1
  simp [id]
  ring

theorem redistribution_additive (g : ℝ → ℝ) (h0 : g 0 = 0)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g x + g y = g (x+y)+g 0) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y := by
  intro x y hx hy
  linarith [h x y hx hy]

theorem redistribution_nat (g : ℝ → ℝ) (h0 : g 0 = 0)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y) (n : ℕ) :
    g n = n * g 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast
    rw [h _ _ (by positivity) (by norm_num), ih]
    ring

theorem redistribution_rational (g : ℝ → ℝ) (h0 : g 0 = 0)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y)
    (p q : ℕ) (hq : 0 < q) : g ((p:ℝ)/q) = ((p:ℝ)/q)*g 1 := by
  have hn (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : g ((n:ℝ)*t) = n*g t := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, h _ _ (by positivity) ht, ih]
      ring
  have hh := hn ((p:ℝ)/q) (by positivity) q
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show (q:ℝ)*((p:ℝ)/q) = p by field_simp, redistribution_nat g h0 h p] at hh
  field_simp
  nlinarith

theorem redistribution_real (g : ℝ → ℝ) (h0 : g 0 = 0)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y)
    (x : ℝ) (hx : 0 ≤ x) : g x = x*g 1 := by
  classical
  have mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : g a ≤ g b := by
    have hh := h a (b-a) ha (by linarith)
    rw [show a+(b-a)=b by ring] at hh
    linarith [hn (b-a) (by linarith)]
  have rat_eq (r : ℚ) (hr : 0 ≤ r) : g (r:ℝ) = (r:ℝ)*g 1 := by
    have hnum := Rat.num_nonneg.mpr hr
    have hcast : (r:ℝ) = (r.num.toNat:ℝ)/r.den := by
      rw [Rat.cast_def]
      have hh : (r.num.toNat:ℝ) = (r.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum
      rw [hh]
    rw [hcast]
    exact redistribution_rational g h0 h r.num.toNat r.den r.den_pos
  rcases (hn 1 (by norm_num)).eq_or_lt with hzero|hpos
  · obtain ⟨n, hn'⟩ := exists_nat_gt x
    have hle := mono x (n:ℝ) hx hn'.le
    rw [redistribution_nat g h0 h n, ← hzero, mul_zero] at hle
    rw [← hzero, mul_zero]
    exact le_antisymm hle (hn x hx)
  · apply le_antisymm
    · by_contra! hgt
      have hdiv : x < g x/g 1 := (lt_div_iff₀ hpos).mpr hgt
      obtain ⟨r, hl, hu⟩ := exists_rat_btwn hdiv
      have hr : (0:ℚ) ≤ r := by exact_mod_cast hx.trans hl.le
      have hle := mono x (r:ℝ) hx hl.le
      rw [rat_eq r hr] at hle
      exact (not_lt_of_ge hle) ((lt_div_iff₀ hpos).mp hu)
    · by_contra! hlt
      have hdiv : g x/g 1 < x := (div_lt_iff₀ hpos).mpr hlt
      obtain ⟨r, hl, hu⟩ := exists_rat_btwn hdiv
      have hrR : (0:ℝ) ≤ r := (div_nonneg (hn x hx) hpos.le).trans hl.le
      have hr : (0:ℚ) ≤ r := by exact_mod_cast hrR
      have hle := mono (r:ℝ) x hrR hu.le
      rw [rat_eq r hr] at hle
      exact (not_lt_of_ge hle) ((div_lt_iff₀ hpos).mp hl)

theorem two_directions_selected (d : ℕ) (c : ℝ) (hc : c > 0)
    (h : c*(2:ℝ)^((d:ℝ)/2) = 2*c) : d = 2 := by
  have he : (2:ℝ)^((d:ℝ)/2) = (2:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    apply (mul_left_cancel₀ hc.ne')
    linarith
  have hh := (Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp he
  have hd : (d:ℝ)=2 := by linarith
  exact_mod_cast hd

theorem two_direction_additive (c s t : ℝ) : c*(s+t)=c*s+c*t := by ring

theorem inherited_not_additive (s : ℝ) (hs : 0 < s) :
    1-Real.exp (-(s+s)) < 2*(1-Real.exp (-s)) := by
  have h : Real.exp (-s) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs)
  have hh : 0 < (1-Real.exp (-s))^2 := sq_pos_of_pos (by linarith)
  rw [neg_add, Real.exp_add]
  nlinarith
end Threshold

section Recurrence
theorem antipodal_quotient {w z : ℂ} : w^2=z^2 ↔ w=z ∨ w=-z := by
  constructor
  · intro h
    have h0 : (w-z)*(w+z)=0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h0|h0
    · left; linear_combination h0
    · right; linear_combination h0
  · rintro (rfl|rfl) <;> ring

theorem ellipse_focus_identity (u v : ℝ) :
    ((u^2+v^2)/2)^2-(u*v)^2=((u^2-v^2)/2)^2 := by ring

theorem quadratic_area_pairing (x y dx dy : ℝ) :
    ((x^2-y^2)*(2*x*dy+2*y*dx)-(2*x*y)*(2*x*dx-2*y*dy))/2
      = (x^2+y^2)*(x*dy-y*dx) := by ring

theorem phase_read_pairing (u v phi : ℝ) :
    (u*Real.cos phi)*(v*Real.cos phi) -
      (v*Real.sin phi)*(-u*Real.sin phi) = u*v := by
  calc
    _ = u*v*(Real.sin phi^2+Real.cos phi^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem areal_count_constant (u v p c s : ℝ) (hp : p ≠ 0) (hc : c ≠ 0) :
    u*v*s = (u*v/(p*c))*(p*c*s) := by
  field_simp
  ring

theorem quadratic_phase_threshold (u v phi : ℝ) :
    (u*Real.cos phi)^2+(v*Real.sin phi)^2 =
      (u^2+v^2)/2+(u^2-v^2)/2*Real.cos (2*phi) := by
  rw [Real.cos_two_mul]
  linear_combination (v^2)*(Real.sin_sq_add_cos_sq phi)

theorem anomaly_derivative (e x : ℝ) :
    HasDerivAt (fun t : ℝ => t-e*Real.sin t) (1-e*Real.cos x) x := by
  simpa using (hasDerivAt_id x).sub ((Real.hasDerivAt_sin x).const_mul e)

theorem anomaly_integral (e E : ℝ) :
    (∫ x in (0:ℝ)..E, (1-e*Real.cos x)) = E-e*Real.sin E := by
  have hcont : Continuous (fun x : ℝ => 1-e*Real.cos x) :=
    continuous_const.sub (continuous_const.mul Real.continuous_cos)
  calc
    _ = (E-e*Real.sin E)-(0-e*Real.sin 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => anomaly_derivative e x) (hcont.intervalIntegrable 0 E)
    _ = _ := by simp

theorem phase_area_integral (a e E : ℝ) :
    (∫ x in (0:ℝ)..E, a*(1-e*Real.cos x)) = a*(E-e*Real.sin E) := by
  rw [intervalIntegral.integral_const_mul, anomaly_integral]

theorem complete_anomaly_count (a e : ℝ) :
    (∫ x in (0:ℝ)..(2*Real.pi), a*(1-e*Real.cos x)) = 2*Real.pi*a := by
  rw [phase_area_integral, Real.sin_two_pi, mul_zero, sub_zero]
  ring

theorem anomaly_normalization (e : ℝ) :
    (2*Real.pi-e*Real.sin (2*Real.pi))/(2*Real.pi)=1 := by
  rw [Real.sin_two_pi, mul_zero, sub_zero]
  exact div_self (by positivity)

theorem mean_phase_threshold (u v : ℝ) :
    (u^2+v^2)/2 = ((u^2+v^2)/2+(u^2-v^2)/2 +
      ((u^2+v^2)/2-(u^2-v^2)/2))/2 := by ring

noncomputable def shellAreaCount (a : ℝ) : ℝ :=
  (Real.pi * Real.sqrt a) * (Real.pi*a)

theorem shell_area_square (a : ℝ) (ha : 0 ≤ a) :
    shellAreaCount a ^ 2 = Real.pi^4*a^3 := by
  unfold shellAreaCount
  simp only [mul_pow, Real.sq_sqrt ha]
  ring

theorem kepler_scaled (a ell t : ℝ) (ha : 0 < a) (he : ell ≠ 0) :
    (t*shellAreaCount a)^2/(ell*a)^3 = t^2*Real.pi^4/ell^3 := by
  rw [mul_pow, shell_area_square a ha.le]
  field_simp
  ring

theorem fixed_density_linear (a p c : ℝ) :
    p*c*(2*a)=2*(p*c*a) := by ring
end Recurrence

end R2D198
