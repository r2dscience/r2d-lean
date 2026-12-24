import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# R²D Addendum 199: What does π count in physics?
Finite existential replacement, conditional threshold-coefficient selection,
quadratic reference exchange, and downstream calibration identities.
The threshold Riemann-sum convergence of Addendum 198 and the ellipsoid
measure change are manuscript arguments. No physical mapping is an axiom.
-/

open scoped BigOperators Real
open Finset
namespace R2D199

section Finite
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

noncomputable def admitted (a : A → ℝ) (b : B → ℝ) (s : ℝ) : Finset (A × B) := by
  classical
  exact univ.filter fun x => a x.1 + b x.2 ≤ s

noncomputable def retained (a : A → ℝ) (s : ℝ) : Finset A := by
  classical
  exact univ.filter fun x => a x ≤ s

omit [DecidableEq A] in
theorem admitted_iff (a : A → ℝ) (b : B → ℝ) (s : ℝ) (x : A × B) :
    x ∈ admitted a b s ↔ a x.1 + b x.2 ≤ s := by
  classical
  simp [admitted]

omit [DecidableEq A] in
theorem retained_iff (a : A → ℝ) (s : ℝ) (x : A) :
    x ∈ retained a s ↔ a x ≤ s := by
  classical
  simp [retained]

-- The receiving boundary counts each first component once.
omit [DecidableEq A] in
theorem projected_iff (a : A → ℝ) (b : B → ℝ) (s : ℝ) (x : A)
    (hb : ∀ y, 0 ≤ b y) (z : B) (hz : b z = 0) :
    (∃ y, (x,y) ∈ admitted a b s) ↔ x ∈ retained a s := by
  simp only [admitted_iff, retained_iff]
  constructor
  · rintro ⟨y, hy⟩
    linarith [hb y]
  · intro hx
    exact ⟨z, by simpa [hz] using hx⟩

theorem projected_finset (a : A → ℝ) (b : B → ℝ) (s : ℝ)
    (hb : ∀ y, 0 ≤ b y) (z : B) (hz : b z = 0) :
    (admitted a b s).image Prod.fst = retained a s := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨⟨u,v⟩, h, rfl⟩
    exact (projected_iff a b s u hb z hz).mp ⟨v,h⟩
  · intro h
    obtain ⟨v,hv⟩ := (projected_iff a b s x hb z hz).mpr h
    exact ⟨(x,v),hv,rfl⟩

theorem projected_card (a : A → ℝ) (b : B → ℝ) (s : ℝ)
    (hb : ∀ y, 0 ≤ b y) (z : B) (hz : b z = 0) :
    ((admitted a b s).image Prod.fst).card = (retained a s).card := by
  rw [projected_finset a b s hb z hz]

/-- Exact integer multiplicity-ratio version: the last peak can always be attained. -/
def admittedNat (a : A → ℕ) (b : B → ℕ) (p M R : ℕ) : Finset (A × B) :=
  univ.filter fun x => p * M ≤ R * a x.1 * b x.2

def retainedNat (a : A → ℕ) (p R : ℕ) : Finset A :=
  univ.filter fun x => p ≤ R * a x

omit [DecidableEq A] in
theorem projected_nat_iff (a : A → ℕ) (b : B → ℕ) (p M R : ℕ)
    (hM : 0 < M) (hb : ∀ y, b y ≤ M) (z : B) (hz : b z = M) (x : A) :
    (∃ y, (x,y) ∈ admittedNat a b p M R) ↔ x ∈ retainedNat a p R := by
  simp only [admittedNat, retainedNat, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y,hy⟩
    exact Nat.le_of_mul_le_mul_right (hy.trans (Nat.mul_le_mul_left _ (hb y))) hM
  · intro hx
    exact ⟨z, hz ▸ Nat.mul_le_mul_right M hx⟩

theorem projected_nat_finset (a : A → ℕ) (b : B → ℕ) (p M R : ℕ)
    (hM : 0 < M) (hb : ∀ y, b y ≤ M) (z : B) (hz : b z = M) :
    (admittedNat a b p M R).image Prod.fst = retainedNat a p R := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    exact (projected_nat_iff a b p M R hM hb z hz u).mp ⟨v,h⟩
  · intro h
    obtain ⟨v,hv⟩ := (projected_nat_iff a b p M R hM hb z hz x).mpr h
    exact ⟨(x,v),hv,rfl⟩

theorem projected_nat_card (a : A → ℕ) (b : B → ℕ) (p M R : ℕ)
    (hM : 0 < M) (hb : ∀ y, b y ≤ M) (z : B) (hz : b z = M) :
    ((admittedNat a b p M R).image Prod.fst).card = (retainedNat a p R).card := by
  rw [projected_nat_finset a b p M R hM hb z hz]

/-- The top label of a finite ordered admissible fiber exists and is unique. -/
theorem outer_label (S : Finset ℕ) (hS : S.Nonempty) :
    ∃! j, j ∈ S ∧ ∀ k ∈ S, k ≤ j := by
  refine ⟨S.max' hS, ⟨S.max'_mem hS, fun k hk => S.le_max' k hk⟩, ?_⟩
  intro y hy
  exact le_antisymm (S.le_max' y hy.1) (hy.2 _ (S.max'_mem hS))

theorem outer_residual (s a v vn : ℝ) (hv : a+v ≤ s) (hn : s < a+vn) :
    0 ≤ s-(a+v) ∧ s-(a+v) < vn-v := by constructor <;> linarith

-- A positive minimum cost shifts the receiving threshold.
omit [DecidableEq A] in
theorem projected_shift (a : A → ℝ) (b : B → ℝ) (s t : ℝ) (x : A)
    (hb : ∀ y, t ≤ b y) (z : B) (hz : b z = t) :
    (∃ y, (x,y) ∈ admitted a b s) ↔ a x ≤ s-t := by
  simp only [admitted_iff]
  constructor
  · rintro ⟨y,hy⟩
    linarith [hb y]
  · intro hx
    exact ⟨z, by linarith⟩
end Finite

section Binomial
theorem binomial_peak_le (m i : ℕ) :
    (2*m).choose i ≤ (2*m).choose m := by
  have h := Nat.choose_le_middle i (2*m)
  simpa using h

/-- The exact finite projection on a binomial continuation fiber, at
    any integer multiplier R.  Index m is the zero imbalance. -/
theorem binomial_projected_finset {A : Type*} [Fintype A] [DecidableEq A]
    (a : A → ℕ) (p R m : ℕ) :
    (admittedNat a (fun i : Fin (2*m+1) => (2*m).choose i.val)
      p ((2*m).choose m) R).image Prod.fst = retainedNat a p R := by
  exact projected_nat_finset a (fun i : Fin (2*m+1) => (2*m).choose i.val)
    p ((2*m).choose m) R (Nat.choose_pos (show m ≤ 2*m by omega))
    (fun i => binomial_peak_le m i.val) ⟨m, by omega⟩ rfl
end Binomial

section Coefficients
/-- Coefficient of the threshold family established in Addendum 198. -/
noncomputable def coeff (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi)^d / Real.Gamma (1+(d:ℝ)/2)

theorem coeff_positive (d : ℕ) : 0 < coeff d := by
  unfold coeff
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

noncomputable def projectedCount (d : ℕ) (s : ℝ) : ℝ :=
  coeff (d-1)*s^(((d-1:ℕ):ℝ)/2)

theorem projected_dim_select (d : ℕ) (c : ℝ) (hc : 0 < c)
    (h : c*(2:ℝ)^(((d-1:ℕ):ℝ)/2)=2*c) : d = 3 := by
  have he : (2:ℝ)^(((d-1:ℕ):ℝ)/2)=(2:ℝ)^(1:ℝ) := by
    rw [Real.rpow_one]
    apply mul_left_cancel₀ hc.ne'
    exact h.trans (mul_comm 2 c)
  have hh := (Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp he
  have hd : ((d-1:ℕ):ℝ)=2 := by
    simpa using (div_eq_iff (by norm_num : (2:ℝ)≠0)).mp hh
  have hd' : d-1=2 := by exact_mod_cast hd
  omega

theorem projected_additive_select (d : ℕ)
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
       projectedCount d (s+t) = projectedCount d s + projectedCount d t) :
    d = 3 := by
  have hh := h 1 1 (by norm_num) (by norm_num)
  unfold projectedCount at hh
  rw [one_add_one_eq_two, Real.one_rpow] at hh
  rw [mul_one] at hh
  exact projected_dim_select d _ (coeff_positive _) (hh.trans (by ring))

theorem coeff_two : coeff 2 = Real.pi := by
  unfold coeff
  have h : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ)=1+1 by norm_num, Real.Gamma_add_one (s:=1) one_ne_zero, Real.Gamma_one]
    norm_num
  rw [show (1:ℝ)+(2:ℕ)/2=2 by norm_num, h, div_one, Real.sq_sqrt Real.pi_pos.le]

theorem coeff_three : coeff 3 = 4*Real.pi/3 := by
  unfold coeff
  have hg : Real.Gamma (5/2) = (3/4)*Real.sqrt Real.pi := by
    rw [show (5:ℝ)/2=3/2+1 by ring, Real.Gamma_add_one (by norm_num)]
    rw [show (3:ℝ)/2=1/2+1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [show (1:ℝ)+(3:ℕ)/2=5/2 by norm_num, hg]
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  field_simp
  ring

theorem projected_three (s : ℝ) : projectedCount 3 s = Real.pi*s := by
  unfold projectedCount
  norm_num [coeff_two, Real.rpow_one]

theorem projected_three_additive (s t : ℝ) :
    projectedCount 3 (s+t) = projectedCount 3 s + projectedCount 3 t := by
  simp only [projected_three]
  ring

theorem projected_additive_iff (d : ℕ) :
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
       projectedCount d (s+t) = projectedCount d s + projectedCount d t) ↔ d = 3 := by
  constructor
  · exact projected_additive_select d
  · rintro rfl s t _ _
    exact projected_three_additive s t

theorem disk_shell (r : ℝ) :
    HasDerivAt (fun x : ℝ => coeff 2*x^2) (2*Real.pi*r) r := by
  rw [coeff_two]
  convert ((hasDerivAt_id r).pow 2).const_mul Real.pi using 1
  simp [id]
  ring

theorem sphere_shell (r : ℝ) :
    HasDerivAt (fun x : ℝ => coeff 3*x^3) (4*Real.pi*r^2) r := by
  rw [coeff_three]
  convert ((hasDerivAt_id r).pow 3).const_mul (4*Real.pi/3) using 1
  simp [id]
  ring

theorem quarter_identity (r : ℝ) : 4*projectedCount 3 (r^2) = 4*Real.pi*r^2 := by
  rw [projected_three]
  ring

theorem quarter_ratio (r : ℝ) (hr : r ≠ 0) :
    projectedCount 3 (r^2)/(4*Real.pi*r^2) = 1/4 := by
  rw [projected_three]
  have hp := Real.pi_ne_zero
  field_simp
  ring

theorem stretched_shell_ratio (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    projectedCount 3 (r^2)/(a*4*Real.pi*r^2) = 1/(4*a) := by
  rw [projected_three]
  have hp := Real.pi_ne_zero
  field_simp
  ring

theorem stretched_eighth (r : ℝ) (hr : r ≠ 0) :
    projectedCount 3 (r^2)/(2*4*Real.pi*r^2) = 1/8 := by
  rw [stretched_shell_ratio 2 r (by norm_num) hr]
  norm_num
end Coefficients

section Quadratic
/-- Complete a square along the discarded comparison. -/
theorem complete_square (a b h z : ℝ) (hh : h ≠ 0) :
    a+2*b*z+h*z^2 = a-b^2/h+h*(z+b/h)^2 := by
  field_simp
  ring

theorem schur_projection_iff (a b h s : ℝ) (hh : 0 < h) :
    (∃ z : ℝ, a+2*b*z+h*z^2 ≤ s) ↔ a-b^2/h ≤ s := by
  constructor
  · rintro ⟨z,hz⟩
    rw [complete_square a b h z hh.ne'] at hz
    exact (le_add_of_nonneg_right (mul_nonneg hh.le (sq_nonneg (z+b/h)))).trans hz
  · intro hs
    refine ⟨-b/h,?_⟩
    rw [complete_square a b h _ hh.ne', show -b/h+b/h=0 by ring]
    simpa using hs

theorem schur_determinant3 (a b c p q h : ℝ) (hh : h ≠ 0) :
    h*((a-p^2/h)*(c-q^2/h)-(b-p*q/h)^2)
      = a*c*h+2*b*p*q-a*q^2-c*p^2-h*b^2 := by
  field_simp
  ring

/-- Equal normalized tests along two individual labels and their joint label
    exclude their symmetric cross term. No spectral premise is required. -/
theorem reference_pair (a b c k : ℝ)
    (ha : a=k) (hc : c=k) (hpair : a+2*b+c=2*k) : b=0 := by linarith

theorem reference_matrix {I : Type*} [DecidableEq I] (H : I → I → ℝ) (k : ℝ)
    (hs : ∀ i j, H i j=H j i)
    (hd : ∀ i, H i i=k)
    (hp : ∀ i j, i≠j → H i i+H i j+H j i+H j j=2*k) :
    ∀ i j, H i j = if i=j then k else 0 := by
  intro i j
  by_cases hij : i=j
  · subst j
    simp [hd]
  · rw [if_neg hij]
    linarith [hp i j hij, hs i j, hd i, hd j]

/-- Equality of projected coefficients (under the determinant comparison)
    implies equality of their squared reference form values. -/
theorem reference_sqrt_equal (D x y : ℝ) (hD : D > 0) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : D*Real.sqrt x = D*Real.sqrt y) : x=y := by
  have hh : Real.sqrt x = Real.sqrt y := mul_left_cancel₀ hD.ne' h
  rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy, hh]

theorem reference_diag_select {I : Type*} [DecidableEq I] (H : I → I → ℝ)
    (k D : ℝ) (hD : D > 0) (hk : 0 ≤ k)
    (hs : ∀ i j, H i j=H j i)
    (hdpos : ∀ i, 0 ≤ H i i)
    (hppos : ∀ i j, i≠j → 0 ≤ (H i i+H i j+H j i+H j j)/2)
    (hd : ∀ i, D*Real.sqrt (H i i)=D*Real.sqrt k)
    (hp : ∀ i j, i≠j → D*Real.sqrt ((H i i+H i j+H j i+H j j)/2)=D*Real.sqrt k) :
    ∀ i j, H i j = if i=j then k else 0 := by
  apply reference_matrix H k hs
  · intro i
    exact reference_sqrt_equal D _ _ hD (hdpos i) hk (hd i)
  · intro i j hij
    have hh := reference_sqrt_equal D _ _ hD (hppos i j hij) hk (hp i j hij)
    simpa [mul_comm] using (div_eq_iff (by norm_num : (2:ℝ)≠0)).mp hh

theorem anisotropic_additivity (c s t : ℝ) :
    c*(s+t)=c*s+c*t := by ring
end Quadratic

section Calibrations
theorem inverse_shell (J r : ℝ) (hr : r ≠ 0) :
    J/(4*Real.pi*r^2) = (J/(4*Real.pi))/r^2 := by
  have hp := Real.pi_ne_zero
  field_simp

theorem gravitational_read (G M r : ℝ) (hr : r ≠ 0) :
    (4*Real.pi*G*M)/(4*Real.pi*r^2)=G*M/r^2 := by
  have hp := Real.pi_ne_zero
  field_simp
  ring

theorem tidal_source_factor (G c K : ℝ) (hc : c ≠ 0)
    (h : K*c^2/2 = 4*Real.pi*G/c^2) :
    K=8*Real.pi*G/c^4 := by
  apply (eq_div_iff (pow_ne_zero 4 hc)).2
  have hh : K*c^2/2*c^2 = 4*Real.pi*G := by
    rw [h]; field_simp
  linear_combination 2*hh

theorem radiation_quarter (B c : ℝ) (hc : c ≠ 0) :
    Real.pi*B = (c/4)*(4*Real.pi*B/c) := by
  field_simp
  ring

theorem radiation_density (g E f c occ : ℝ) (hc : c ≠ 0) :
    4*Real.pi/c*(g*E*f^2/c^2*occ)=4*Real.pi*g*E*f^2/c^3*occ := by
  field_simp
  ring

theorem planck_prefactor (h f c occ : ℝ) (hc : c ≠ 0) :
    4*Real.pi/c*(2*h*f^3/c^2*occ)=8*Real.pi*h*f^3/c^3*occ := by
  field_simp
  ring

theorem thermal_moment_from_zeta (z : ℝ) (hz : z=Real.pi^4/90) :
    6*z=Real.pi^4/15 := by rw [hz]; ring

theorem stefan_h (k h c : ℝ) (hh : h ≠ 0) (hc : c ≠ 0) :
    Real.pi*(2*k^4/(h^3*c^2))*(Real.pi^4/15)=2*Real.pi^5*k^4/(15*h^3*c^2) := by
  field_simp
  ring

theorem stefan_hbar (k hb c : ℝ) (hh : hb ≠ 0) (hc : c ≠ 0) :
    2*Real.pi^5*k^4/(15*(2*Real.pi*hb)^3*c^2)=Real.pi^2*k^4/(60*hb^3*c^2) := by
  have hp := Real.pi_ne_zero
  field_simp
  ring

theorem horizon_projected_area (r ell : ℝ) (hell : ell ≠ 0) :
    projectedCount 3 ((r/ell)^2)=(4*Real.pi*r^2)/(4*ell^2) := by
  rw [projected_three]
  field_simp
  ring

theorem log_multiplicity_calibration (b : ℝ) (N : ℕ) :
    Real.log (b^N)=(N:ℝ)*Real.log b := by
  rw [Real.log_pow]

theorem entropy_counterexample (N : ℕ) (hN : 0 < N) :
    Real.log ((2:ℝ)^N) < Real.log ((3:ℝ)^N) := by
  rw [Real.log_pow, Real.log_pow]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by exact_mod_cast hN)

theorem common_clock_four (G L c hb : ℝ) (hL : L ≠ 0) (hc : c ≠ 0) :
    (8*Real.pi*G*L/c^4)*(hb*c/(2*Real.pi*L))=4*(G*hb/c^3) := by
  have hp := Real.pi_ne_zero
  field_simp
  ring
end Calibrations

section Thermal
open MeasureTheory Set

theorem sum_squares (m : ℕ) :
    (∑ j ∈ range (m+1), (j:ℝ)^2) = (m:ℝ)*(m+1)*(2*m+1)/6 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem sum_fourths (m : ℕ) :
    (∑ j ∈ range (m+1), (j:ℝ)^4) =
      (m:ℝ)*(m+1)*(2*m+1)*(3*(m:ℝ)^2+3*m-1)/30 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- Exact variance of the quadratic reading on the centered odd cycle. -/
theorem finite_cycle_variance (m : ℕ) :
    let N : ℝ := 2*m+1
    2*(∑ j ∈ range (m+1), (j:ℝ)^4)/N^5 -
      (2*(∑ j ∈ range (m+1), (j:ℝ)^2)/N^3)^2 =
      (N^2-1)*(N^2-4)/(180*N^4) := by
  dsimp
  rw [sum_squares,sum_fourths]
  have hN : (2*(m:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring

theorem zeta_four_shift :
    HasSum (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^4) (Real.pi^4/90) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simpa using h

theorem repeatable_occupancy (x : ℝ) (hx : x > 0) :
    HasSum (fun n : ℕ => Real.exp (-((n:ℝ)+1)*x)) (1/(Real.exp x-1)) := by
  have hr : Real.exp (-x) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le hr).mul_left (Real.exp (-x))
  convert h using 1
  · ext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · have ep : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by
      rw [← Real.exp_zero]; exact ne_of_gt (Real.exp_lt_exp.mpr hx))
    have en : Real.exp x ≠ 0 := Real.exp_ne_zero x
    rw [Real.exp_neg]
    field_simp

theorem gamma_four : Real.Gamma 4 = 6 := by
  have h := Real.Gamma_nat_eq_factorial 3
  norm_num at h ⊢

theorem exp_moment (a : ℝ) (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), x^3*Real.exp (-a*x)) = 6/a^4 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=a) (by norm_num) ha
  norm_num [gamma_four] at h
  have h3 (x : ℝ) : x^(3:ℝ)=x^(3:ℕ) := by exact Real.rpow_natCast x 3
  have h4 (x : ℝ) : x^(4:ℝ)=x^(4:ℕ) := by exact Real.rpow_natCast x 4
  simp_rw [h3,h4] at h
  calc
    _ = a⁻¹^4*6 := by simpa only [neg_mul] using h
    _ = _ := by rw [inv_pow]; ring


theorem exp_moment_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x^3*Real.exp (-a*x)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=3) (b:=a)
    (by norm_num) (by norm_num) ha
  simpa [Real.rpow_one, ← Real.rpow_natCast] using h

theorem thermal_sum_integral :
    (∫ x in Ioi (0:ℝ), x^3/(Real.exp x-1)) = Real.pi^4/15 := by
  let F : ℕ → ℝ → ℝ := fun n x => x^3*Real.exp (-((n:ℝ)+1)*x)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hI : ∀ n, Integrable (F n) μ := by
    intro n
    exact exp_moment_integrable ((n:ℝ)+1) (by positivity)
  have hM : ∀ n, (∫ x, F n x ∂μ)=6/((n:ℝ)+1)^4 := by
    intro n
    exact exp_moment _ (by positivity)
  have hnorm : ∀ n, (∫ x, ‖F n x‖ ∂μ) = 6/((n:ℝ)+1)^4 := by
    intro n
    rw [← hM n]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    exact Real.norm_of_nonneg (by dsimp [F]; positivity)
  have hs : HasSum (fun n : ℕ => 6/((n:ℝ)+1)^4) (Real.pi^4/15) := by
    convert zeta_four_shift.mul_left (6:ℝ) using 1
    · ext n; ring
    · ring
  have hs' : Summable (fun n : ℕ => ∫ x, ‖F n x‖ ∂μ) := by
    simp_rw [hnorm]
    exact hs.summable
  have hsum := integral_tsum_of_summable_integral_norm hI hs'
  have hpoint : (∫ x, (∑' n, F n x) ∂μ) = ∫ x, x^3/(Real.exp x-1) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have occ := (repeatable_occupancy x hx).mul_left (x^3)
    simpa [F, div_eq_mul_inv] using occ.tsum_eq
  rw [hpoint] at hsum
  simp_rw [hM] at hsum
  exact hsum.symm.trans hs.tsum_eq
end Thermal

end R2D199
