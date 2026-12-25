import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite angular means under reciprocal support

Angles use radians. The excess is the azimuthal angle per unit radial
angle, minus one. Its average is the excess in turns per radial cycle.
-/
namespace R2D210.Mean
open Real Finset Filter Topology
noncomputable section
set_option autoImplicit false

def excess (z : ℝ) : ℝ := 1 / √(1-z) - 1

def model (x q : ℝ) : ℝ := excess ((6+2*q)*x)

def estimate (z : ℝ) : ℝ := z/2 + (3/8)*z^2

def correction (e : ℝ) : ℝ := (3/8)*(36+2*e^2)

theorem identity {t : ℝ} (ht : 0 < t) :
    excess (1-t^2) - estimate (1-t^2) =
    (1-t)^3 * (3*t^2 + 9*t + 8)/(8*t) := by
  unfold excess estimate
  rw [sub_sub_cancel, Real.sqrt_sq ht.le]
  field_simp
  ring

theorem remainder {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    0 ≤ excess z - estimate z ∧ excess z - estimate z ≤ z^3 := by
  let t := √(1-z)
  have h0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t^2 = 1-z := Real.sq_sqrt (by linarith)
  have hlo : 2/3 ≤ t := by nlinarith
  have hhi : t ≤ 1 := by nlinarith
  have ht : 0 < t := by linarith
  have hn : 0 ≤ 1-t := by linarith
  have num : 3*t^2+9*t+8 ≤ 20 := by nlinarith
  have den : 20 ≤ (1+t)^3*(8*t) := by
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/3)
      (show 5/3 ≤ 1+t by linarith) 3
    have b := mul_le_mul a (show 16/3 ≤ 8*t by linarith)
      (by norm_num) (by positivity)
    linarith
  rw [show z = 1-t^2 by linarith, identity ht]
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : 0 < 8*t)]
    apply (mul_le_mul_of_nonneg_left (num.trans den) (pow_nonneg hn 3)).trans
    exact le_of_eq (by ring)

theorem local_bound {x q : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/16) (hq : |q| ≤ 1) :
    0 ≤ model x q - estimate ((6+2*q)*x) ∧
      model x q - estimate ((6+2*q)*x) ≤ 512*x^3 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  have hz : 0 ≤ (6+2*q)*x := mul_nonneg (by linarith) hx
  have h8 : (6+2*q)*x ≤ 8*x := mul_le_mul_of_nonneg_right (by linarith) hx
  obtain ⟨a,b⟩ := remainder hz (by linarith)
  exact ⟨a, b.trans ((pow_le_pow_left₀ hz h8 3).trans (le_of_eq (by ring)))⟩

theorem positive {x q : ℝ} (hx : 0 < x) (hu : x ≤ 1/16) (hq : |q| ≤ 1) :
    0 < model x q := by
  have pos : 0 < (6+2*q)*x := mul_pos (by linarith [(abs_le.mp hq).1]) hx
  have a := (local_bound hx.le hu hq).1
  unfold estimate at a
  linarith [sq_nonneg ((6+2*q)*x)]

variable {ι : Type*} (s : Finset ι) (q : ι → ℝ)

def average (x : ℝ) : ℝ := (∑ i ∈ s, model x (q i)) / s.card

theorem moments {e : ℝ} (h₁ : ∑ i ∈ s, q i = 0)
    (h₂ : ∑ i ∈ s, (q i)^2 = s.card*e^2/2) (x : ℝ) :
    ∑ i ∈ s, estimate ((6+2*q i)*x) = s.card*(3*x + correction e*x^2) := by
  have form (y : ℝ) : estimate ((6+2*y)*x) =
      (3*x+27/2*x^2) + (x+9*x^2)*y + (3/2*x^2)*y^2 := by
    unfold estimate
    ring
  simp_rw [form]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₁,h₂,sum_const,
    nsmul_eq_mul]
  unfold correction
  ring

theorem finite_bound {e x : ℝ} (hs : s.Nonempty) (hq : ∀ i ∈ s, |q i| ≤ 1)
    (h₁ : ∑ i ∈ s, q i = 0) (h₂ : ∑ i ∈ s, (q i)^2 = s.card*e^2/2)
    (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    0 ≤ average s q x - (3*x + correction e*x^2) ∧
      average s q x - (3*x + correction e*x^2) ≤ 512*x^3 := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have lo := sum_nonneg (s:=s) (fun i hi => (local_bound hx hu (hq i hi)).1)
  have up := sum_le_sum (s:=s) (fun i hi => (local_bound hx hu (hq i hi)).2)
  rw [sum_sub_distrib, moments s q h₁ h₂ x] at lo up
  rw [sum_const, nsmul_eq_mul] at up
  unfold average
  constructor
  · rw [sub_nonneg,le_div_iff₀ hc]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hc]
    linarith


/-- With only the first moment, one can still isolate the leading term. -/
theorem coarse {x q : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/16) (hq : |q| ≤ 1) :
    6*x^2 ≤ model x q - (3+q)*x ∧ model x q - (3+q)*x ≤ 56*x^2 := by
  obtain ⟨lo,up⟩ := local_bound hx hu hq
  unfold estimate at lo up
  have l := mul_le_mul_of_nonneg_right
    (show 4 ≤ 6+2*q by linarith [(abs_le.mp hq).1]) hx
  have u := mul_le_mul_of_nonneg_right
    (show 6+2*q ≤ 8 by linarith [(abs_le.mp hq).2]) hx
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 4*x) l 2
  have h8 := pow_le_pow_left₀ (le_trans (by positivity : 0 ≤ 4*x) l) u 2
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  constructor <;> linarith

theorem first {x : ℝ} (hs : s.Nonempty) (hq : ∀ i ∈ s, |q i| ≤ 1)
    (h₁ : ∑ i ∈ s, q i = 0) (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    6*x^2 ≤ average s q x - 3*x ∧ average s q x - 3*x ≤ 56*x^2 := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have lo := sum_le_sum (s:=s) (fun i hi => (coarse hx hu (hq i hi)).1)
  have up := sum_le_sum (s:=s) (fun i hi => (coarse hx hu (hq i hi)).2)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, sum_add_distrib, h₁,
      sum_const, nsmul_eq_mul] at lo up
  unfold average
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hc]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hc]
    linarith

/-- Four equally spaced radial labels can start at any angle.
Their first and second moments are already the full-circle moments. -/
def four (x e a : ℝ) : ℝ :=
  (model x (e*cos a) + model x (e*cos (a+π/2)) +
   model x (e*cos (a+π)) + model x (e*cos (a+π+π/2)))/4

theorem quarter_moments (e a : ℝ) :
    e*cos a + e*cos (a+π/2) + e*cos (a+π) + e*cos (a+π+π/2) = 0 ∧
    (e*cos a)^2 + (e*cos (a+π/2))^2 + (e*cos (a+π))^2 + (e*cos (a+π+π/2))^2 =
      2*e^2 := by
  rw [cos_add_pi_div_two,cos_add_pi_div_two,cos_add_pi,sin_add_pi]
  constructor
  · ring
  · linear_combination 2*e^2 * sin_sq_add_cos_sq a

theorem four_bound {x e : ℝ} (a : ℝ) (he : |e| ≤ 1)
    (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    0 ≤ four x e a - (3*x + correction e*x^2) ∧
    four x e a - (3*x + correction e*x^2) ≤ 512*x^3 := by
  have b (v : ℝ) : |e*cos v| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ he (abs_nonneg _) (abs_cos_le_one v)
  let q₁ := e*cos a
  let q₂ := e*cos (a+π/2)
  let q₃ := e*cos (a+π)
  let q₄ := e*cos (a+π+π/2)
  have h₁ : q₁ + q₂ + q₃ + q₄ = 0 := (quarter_moments e a).1
  have h₂ : q₁^2 + q₂^2 + q₃^2 + q₄^2 = 2*e^2 := (quarter_moments e a).2
  have avg : estimate ((6+2*q₁)*x) + estimate ((6+2*q₂)*x) +
      estimate ((6+2*q₃)*x) + estimate ((6+2*q₄)*x) = 4*(3*x+correction e*x^2) := by
    unfold estimate correction
    linear_combination (x+9*x^2)*h₁ + (3/2*x^2)*h₂
  obtain ⟨l₁,u₁⟩ := local_bound hx hu (b a)
  obtain ⟨l₂,u₂⟩ := local_bound hx hu (b (a+π/2))
  obtain ⟨l₃,u₃⟩ := local_bound hx hu (b (a+π))
  obtain ⟨l₄,u₄⟩ := local_bound hx hu (b (a+π+π/2))
  unfold four
  dsimp [q₁,q₂,q₃,q₄] at avg
  constructor <;> linarith

/-- Uniform remainder bounds imply both coefficients, even if the
sample family depends on the scale x. -/
theorem limits {f : ℝ → ℝ} {e : ℝ}
    (h : ∀ x : ℝ, 0 < x → x ≤ 1/16 →
      0 ≤ f x - (3*x + correction e*x^2) ∧
      f x - (3*x + correction e*x^2) ≤ 512*x^3) :
    Tendsto (fun x => f x / x) (𝓝[>] (0:ℝ)) (𝓝 3) ∧
    Tendsto (fun x => (f x - 3*x) / x^2) (𝓝[>] (0:ℝ)) (𝓝 (correction e)) := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x ≤ 1/16 := by
    filter_upwards [self_mem_nhdsWithin, hx.eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/16))] with x px ux
    exact ⟨px,ux.le⟩
  have hl : Tendsto (fun x : ℝ => 3 + correction e*x) (𝓝[>] (0:ℝ)) (𝓝 3) := by
    simpa using (hx.const_mul (correction e)).const_add 3
  have hu : Tendsto (fun x : ℝ => 3 + correction e*x + 512*x^2)
      (𝓝[>] (0:ℝ)) (𝓝 3) := by
    simpa using hl.add ((hx.pow 2).const_mul 512)
  have hu' : Tendsto (fun x : ℝ => correction e + 512*x)
      (𝓝[>] (0:ℝ)) (𝓝 (correction e)) := by
    simpa using (hx.const_mul 512).const_add (correction e)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [hs] with x hxx
      rw [le_div_iff₀ hxx.1]
      linarith [(h x hxx.1 hxx.2).1]
    · filter_upwards [hs] with x hxx
      rw [div_le_iff₀ hxx.1]
      linarith [(h x hxx.1 hxx.2).2]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu'
    · filter_upwards [hs] with x hxx
      rw [le_div_iff₀ (pow_pos hxx.1 2)]
      linarith [(h x hxx.1 hxx.2).1]
    · filter_upwards [hs] with x hxx
      rw [div_le_iff₀ (pow_pos hxx.1 2)]
      linarith [(h x hxx.1 hxx.2).2]

theorem four_limits {e : ℝ} (he : |e| ≤ 1) (start : ℝ → ℝ) :
    Tendsto (fun x => four x e (start x) / x) (𝓝[>] (0:ℝ)) (𝓝 3) ∧
    Tendsto (fun x => (four x e (start x) - 3*x) / x^2) (𝓝[>] (0:ℝ))
      (𝓝 (correction e)) :=
  limits (f:=fun x => four x e (start x)) (fun x hx hu => four_bound (start x) he hx.le hu)


/-- Two answers with the same enclosure of the remainder differ by
at most the common allowance. -/
theorem comparison {x e y : ℝ} (a : ℝ) (he : |e| ≤ 1)
    (hx : 0 ≤ x) (hu : x ≤ 1/16)
    (hy : 0 ≤ y - (3*x + correction e*x^2) ∧
      y - (3*x + correction e*x^2) ≤ 512*x^3) :
    |four x e a - y| ≤ 512*x^3 := by
  obtain ⟨hl,hb⟩ := four_bound a he hx hu
  rw [abs_le]
  constructor <;> linarith [hy.1,hy.2]

/-- Two opposite radial labels already recover the linear coefficient. -/
def pair (x q : ℝ) : ℝ := (model x q + model x (-q))/2

def pairCoefficient (q : ℝ) : ℝ := (3/8)*(36+4*q^2)

theorem pair_bound {x q : ℝ} (hq : |q| ≤ 1) (hx : 0 ≤ x) (hu : x ≤ 1/16) :
    0 ≤ pair x q - (3*x+pairCoefficient q*x^2) ∧
    pair x q - (3*x+pairCoefficient q*x^2) ≤ 512*x^3 := by
  obtain ⟨l₁,u₁⟩ := local_bound hx hu hq
  obtain ⟨l₂,u₂⟩ := local_bound (q:= -q) hx hu (by rwa [abs_neg])
  unfold estimate at l₁ u₁ l₂ u₂
  unfold pair pairCoefficient
  constructor <;> linarith

theorem pair_limits {q : ℝ} (hq : |q| ≤ 1) :
    Tendsto (fun x => pair x q / x) (𝓝[>] (0:ℝ)) (𝓝 3) ∧
    Tendsto (fun x => (pair x q - 3*x)/x^2) (𝓝[>] (0:ℝ)) (𝓝 (pairCoefficient q)) := by
  have h : pairCoefficient q = correction (√2*q) := by
    unfold pairCoefficient correction
    rw [mul_pow,Real.sq_sqrt (by norm_num : (2:ℝ) ≥ 0)]
    ring
  rw [h]
  apply limits (f:=fun x => pair x q)
  intro x hx hu
  rw [← h]
  exact pair_bound hq hx.le hu

theorem pair_matches (e q : ℝ) :
    pairCoefficient q = correction e ↔ 2*q^2 = e^2 := by
  unfold pairCoefficient correction
  constructor <;> intro h <;> linarith

end
end R2D210.Mean
