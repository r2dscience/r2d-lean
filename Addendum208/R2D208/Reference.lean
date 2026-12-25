import R2D208.Exchange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Which reference gives an additive extension response?

C₃(s) = (4π/3)s^(3/2) has derivative 2π√s. The comparison with T is encoded by
T'(s) = 2π√s / E(s). Composing T with squaring removes the singularity
from the derivative used in the mean value argument.
-/

namespace R2D208.Reference
open R2D208.Exchange Set
open scoped Real
noncomputable section
set_option autoImplicit false

def C1 (s : ℝ) := √s
def C2 (s : ℝ) := π*s
def C3 (s : ℝ) := (4*π/3)*s*√s

theorem ordered_derivative {s : ℝ} (hs : 0 < s) :
    HasDerivAt C1 (1/(2*√s)) s := Real.hasDerivAt_sqrt hs.ne'

theorem volume_derivative {s : ℝ} (hs : 0 < s) :
    HasDerivAt C3 (2*π*√s) s := by
  have h := ((hasDerivAt_id' s).const_mul (4*π/3)).mul (ordered_derivative hs)
  have hu : √s ≠ 0 := by positivity
  have he : 4*π/3*1*C1 s + 4*π/3*s*(1/(2*√s)) = 2*π*√s := by
    unfold C1
    field_simp
    nlinarith only [congrArg (fun t => π*t) (Real.sq_sqrt hs.le)]
  rw [he] at h
  exact h

theorem shell_density {s : ℝ} (hs : 0 < s) :
    deriv C3 s / deriv C1 s = 4*π*s := by
  rw [(volume_derivative hs).deriv, (ordered_derivative hs).deriv, one_div, div_inv_eq_mul]
  linear_combination 4 * π * Real.sq_sqrt hs.le

theorem four_projections {s : ℝ} (hs : 0 < s) :
    deriv C3 s / deriv C1 s = 4*C2 s := by
  rw [shell_density hs, C2]
  ring

theorem third_readings {s : ℝ} (hs : 0 < s) :
    C3 s / C2 s = 4*√s/3 := by
  unfold C3 C2
  field_simp
  ring

theorem signed_reference {s : ℝ} (hs : 0 < s) :
    deriv C3 s / deriv (fun x => 2 * C1 x) s = 2*π*s := by
  rw [(volume_derivative hs).deriv, ((ordered_derivative hs).const_mul 2).deriv]
  have hn : √s ≠ 0 := by positivity
  field_simp
  nlinarith only [congrArg (fun t => π*t) (Real.sq_sqrt hs.le)]

variable {T E : ℝ → ℝ}

theorem transformed {x : ℝ} (hx : 0 < x) (h0 : E 0 = 0)
    (hp : ∀ s : ℝ, 0 < s → 0 < E s) (ha : AdditiveOnPositive E)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt T (2*π*√s / E s) s) :
    HasDerivAt (fun u => T (u^2)) (4*π/E 1) x := by
  have eq : E (x^2) = x^2 * E 1 :=
    linear h0 ha (fun s hs => (hp s hs).le) (sq_nonneg x)
  have hn := (hp 1 (by norm_num)).ne'
  have dg := (hd (x^2) (by positivity)).comp x (hasDerivAt_pow 2 x)
  rw [eq, Real.sqrt_sq hx.le] at dg
  have hmul : 2*π*x/(x^2*E 1)*((↑(2:ℕ):ℝ) * x ^ (2-1:ℕ)) = 4*π/E 1 := by
    norm_num
    field_simp
    ring
  rw [hmul] at dg
  exact dg

theorem reference {s : ℝ} (hs : 0 < s) (h0 : E 0 = 0)
    (hp : ∀ u : ℝ, 0 < u → 0 < E u) (ha : AdditiveOnPositive E)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt T (2*π*√u / E u) u)
    (hc : ContinuousOn T (Ici 0)) (hz : T 0 = 0) :
    T s = (4*π/E 1)*√s := by
  have h := Real.sqrt_pos.mpr hs
  have cont : ContinuousOn (fun x : ℝ => T (x^2)) (Icc 0 (√s)) :=
    hc.comp (continuous_pow 2).continuousOn fun x _ => sq_nonneg x
  obtain ⟨x,_,he⟩ := exists_hasDerivAt_eq_slope (fun x => T (x^2)) (fun _ => 4*π/E 1)
    h cont (fun x hx => transformed hx.1 h0 hp ha hd)
  simp only [Real.sq_sqrt hs.le, zero_pow (by decide : 2 ≠ 0), hz, sub_zero] at he
  exact ((eq_div_iff h.ne').mp he).symm

theorem normalized {s : ℝ} (hs : 0 < s) (h0 : E 0 = 0)
    (hp : ∀ u : ℝ, 0 < u → 0 < E u) (ha : AdditiveOnPositive E)
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt T (2*π*√u / E u) u)
    (hc : ContinuousOn T (Ici 0)) (hz : T 0 = 0) (hu : T 1 = 1) :
    T s = √s ∧ E s = 4*π*s := by
  have h := reference (by norm_num : (0:ℝ)<1) h0 hp ha hd hc hz
  rw [hu, Real.sqrt_one, mul_one] at h
  constructor
  · rw [reference hs h0 hp ha hd hc hz, ← h, one_mul]
  · have hn := (hp 1 (by norm_num)).ne'
    have he : E 1 = 4*π := by simpa using (eq_div_iff hn).mp h
    rw [linear h0 ha (fun u h' => (hp u h').le) hs.le, he, mul_comm]

/-- Formulation directly in terms of a reference T and the differential
response E. The additive law is imposed on E. The zero value of E specifies
the endpoint of its extension to the nonnegative axis. -/
theorem unique_reference
    (h0 : E 0 = 0) (hp : ∀ u : ℝ, 0 < u → 0 < E u) (ha : AdditiveOnPositive E)
    (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ T u)
    (he : ∀ u : ℝ, 0 < u → E u = deriv C3 u / deriv T u)
    (hc : ContinuousOn T (Ici 0)) (hz : T 0 = 0) (hu : T 1 = 1) :
    ∀ s : ℝ, 0 < s → T s = C1 s ∧ E s = 4*C2 s := by
  have ht (u : ℝ) (h : 0 < u) : HasDerivAt T (2*π*√u / E u) u := by
    have eq := he u h
    rw [(volume_derivative h).deriv] at eq
    have ne : deriv T u ≠ 0 := by
      intro hzero
      rw [hzero, div_zero] at eq
      exact (hp u h).ne' eq
    have d : deriv T u = 2*π*√u / E u := by
      rw [eq_div_iff (hp u h).ne', mul_comm]
      exact (eq_div_iff ne).mp eq
    rw [← d]
    exact (hd u h).hasDerivAt
  intro s hs
  obtain ⟨h1,h2⟩ := normalized hs h0 hp ha ht hc hz hu
  exact ⟨h1, by rw [h2,C2]; ring⟩

end
end R2D208.Reference
