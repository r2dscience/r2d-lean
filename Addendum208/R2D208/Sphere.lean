import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring the lattice discrepancy to bounded shifts in squared radius
The analytic input is a hypothesis. The argument of A is squared radius.
No estimate on a binomial shell is assumed.
-/
namespace R2D208.Sphere
open Real Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def vol : ℝ := 4 * π / 3

def Law (A : ℝ → ℕ) : Prop :=
  Tendsto (fun t : ℝ => ((A t : ℝ) - vol*t*√t)/t) atTop (𝓝 0)

theorem sqrt_top : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (b^2))]
    with m hm
  exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hm)

variable {j : ℕ → ℕ} {x : ℝ}

def Scale (j : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun m => (j m : ℝ) / √(m:ℝ)) atTop (𝓝 x)

theorem index_top (h : Scale j x) (hx : 0 < x) :
    Tendsto (fun m => (j m : ℝ)) atTop atTop := by
  unfold Scale at h
  refine (h.pos_mul_atTop hx sqrt_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact div_mul_cancel₀ _ (by positivity)

theorem index_sq (h : Scale j x) :
    Tendsto (fun m => (j m : ℝ)^2 / m) atTop (𝓝 (x^2)) := by
  unfold Scale at h
  simpa only [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using h.pow 2

theorem successor (h : Scale j x) : Scale (fun m => j m + 1) x := by
  unfold Scale at *
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
    h.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop sqrt_top)

theorem eventual_size (h : Scale j x) :
    ∀ᶠ m in atTop, 0 < m ∧ 2*j m ≤ m ∧ (j m:ℝ)^2 ≤ (x^2+1)*m := by
  have hsq := index_sq h
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hsq.eventually (gt_mem_nhds (show x^2 < x^2+1 by linarith)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4*(x^2+1)))]
    with m hm hs hg
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb := ((div_lt_iff₀ hm').mp hs).le
  refine ⟨hm,?_,hb⟩
  change 4*(x^2+1) ≤ (m:ℝ) at hg
  have : 2*(j m:ℝ) ≤ m := by
    nlinarith [mul_le_mul_of_nonneg_right hg hm'.le, Nat.cast_nonneg (α:=ℝ) (j m)]
  exact_mod_cast this

theorem shifted {A : ℝ → ℕ} (hs : Law A) (hj : Tendsto (fun m => (j m : ℝ)) atTop atTop)
    (c : ℝ) : Tendsto (fun m => ((A ((j m:ℝ)^2 + c):ℝ) - vol * (j m : ℝ)^3) /
      (j m : ℝ)^2) atTop (𝓝 0) := by
  let z := fun m => (j m : ℝ)
  change Tendsto z atTop atTop at hj
  let t := fun m => (z m)^2 + c
  have hz : Tendsto (fun m => (z m)^2) atTop atTop := by
    simpa only [sq] using hj.atTop_mul_atTop₀ hj
  have ht : Tendsto t atTop atTop := hz.atTop_add (tendsto_const_nhds (x:=c))
  have ratio : Tendsto (fun m => t m / (z m)^2) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=c)).div_atTop hz)
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with m hm
    dsimp only [t]
    change 0 < z m at hm
    rw [add_div, div_self (by positivity)]
  have rad : Tendsto (fun m => √(t m)/z m) atTop (𝓝 1) := by
    have hh := ratio.sqrt
    rw [Real.sqrt_one] at hh
    refine hh.congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with m hm
    rw [Real.sqrt_div hm,Real.sqrt_sq (show 0 ≤ z m by unfold z; positivity)]
  have hr : Tendsto (fun m => √(t m) + z m) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_left (Real.sqrt_nonneg _)) hj
  have gap : Tendsto (fun m => √(t m) - z m) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x:=c)).div_atTop hr).congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0),
      hr.eventually (eventually_gt_atTop 0)] with m hm hp
    rw [div_eq_iff (ne_of_gt hp),mul_comm,← sq_sub_sq,Real.sq_sqrt hm]
    unfold t
    ring
  unfold Law at hs
  have H := ((hs.comp ht).mul ratio).add
    ((tendsto_const_nhds (x:=vol)).mul
      (gap.add ((tendsto_const_nhds (x:=c)).mul (rad.div_atTop hj))))
  simp only [zero_mul,mul_zero,zero_add] at H
  refine H.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hj.eventually (eventually_gt_atTop 0)] with m hm hp
  change 0 < t m at hm
  change 0 < z m at hp
  change ((A (t m):ℝ) - vol*t m*√(t m))/t m * (t m/z m^2)
    + vol*(√(t m) - z m + c*(√(t m)/z m/z m)) =
    ((A (t m):ℝ) - vol*z m^3)/z m^2
  field_simp
  unfold t
  ring

end
end R2D208.Sphere
