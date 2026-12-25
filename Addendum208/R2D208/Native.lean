import R2D208.Approximation
import R2D208.Projected
import R2D208.Sphere

/-! # Single marks and bands at native resolution
The only external input in these shell limits is the stated asymptotic
on the closed integer ball count, as a function of squared radius.
-/
namespace R2D208.Native
open Real Filter Sphere Binomial Approximation
open scoped Topology
noncomputable section
set_option autoImplicit false

def Discrepancy : Prop := Sphere.Law (fun t => (ball t).card)

variable {j L U : ℕ → ℕ} {x h : ℝ}

theorem deficit (hj : Scale j x) :
    Tendsto (fun m => q m (j m)) atTop (𝓝 (x^2)) := by
  let C := x^2 + 1
  let B := C/2 + 4*C^2
  have b : Tendsto (fun m : ℕ => B/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lo := (index_sq hj).sub b
  have hi := (index_sq hj).add b
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have bounds : ∀ᶠ m in atTop, (j m:ℝ)^2/m - B/m ≤ q m (j m) ∧
      q m (j m) ≤ (j m:ℝ)^2/m + B/m := by
    filter_upwards [eventual_size hj] with m hh
    obtain ⟨hm,hsize,hc⟩ := hh
    have H : |(m:ℝ)*q m (j m) - (j m:ℝ)^2| ≤ B :=
      Estimates.uniform increments hm hsize le_rfl hc
    have hp : 0 < (m:ℝ) := by exact_mod_cast hm
    rw [abs_le] at H
    rw [← sub_div, ← add_div,div_le_iff₀ hp,le_div_iff₀ hp]
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (bounds.mono fun _ a => a.1)
    (bounds.mono fun _ a => a.2)

theorem count_error (law : Discrepancy) (hj : Scale j x) (hx : 0 < x) :
    Tendsto (fun m => ((F m (j m):ℝ) - vol*(j m:ℝ)^3) / m) atTop (𝓝 0) := by
  let d := slack (x^2+1)
  have top := index_top hj hx
  have lo := shifted (A:=fun t => (ball t).card) law top (-d)
  have hi := shifted (A:=fun t => (ball t).card) law top d
  have H : Tendsto (fun m => ((F m (j m):ℝ) - vol*(j m:ℝ)^3) / (j m:ℝ)^2)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventual_size hj] with m hh
      obtain ⟨hm,hs,hc⟩ := hh
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine sub_le_sub ?_ le_rfl
      change ((ball ((j m:ℝ)^2 + -d)).card:ℝ) ≤ F m (j m)
      rw [← sub_eq_add_neg]
      exact_mod_cast (sandwich hm hs (by positivity) hc).1
    · filter_upwards [eventual_size hj] with m hh
      obtain ⟨hm,hs,hc⟩ := hh
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      refine sub_le_sub ?_ le_rfl
      exact_mod_cast (sandwich hm hs (by positivity) hc).2
  have t := H.mul (index_sq hj)
  rw [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with m hm
  rw [← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hm))]

theorem single_mark (law : Discrepancy) (hj : Scale j x) (hx : 0 < x) :
    Tendsto (fun m => (K m (j m):ℝ) / m) atTop (𝓝 (4*π*x^2)) := by
  have h0 := count_error law hj hx
  have h1 := count_error law (successor hj) hx
  have h2 := (index_sq hj).const_mul (3:ℝ)
  have hm := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold Scale at hj
  have hjm := hj.div_atTop sqrt_top
  have a := (h1.sub h0).add (((h2.add (hjm.const_mul 3)).add hm).const_mul vol)
  rw [show 0-0 + vol*(3*x^2+3*0+0) = 4*π*x^2 by unfold vol; ring] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm'
  have hne : (0:ℝ) < m := by exact_mod_cast hm'
  rw [shell_diff,div_div,← sq,Real.sq_sqrt hne.le]
  push_cast
  ring

theorem cumulative (law : Discrepancy) (hj : Scale j x) (hx : 0 < x) :
    Tendsto (fun m => (F m (j m):ℝ) / m / √(m:ℝ)) atTop (𝓝 (vol*x^3)) := by
  have a := (count_error law hj hx).div_atTop sqrt_top
  have b := index_sq hj
  unfold Scale at hj
  have t := a.add ((b.mul hj).const_mul vol)
  rw [zero_add,← pow_succ] at t
  refine t.congr' (Eventually.of_forall fun m => ?_)
  ring

theorem band (law : Discrepancy) (hl : Scale L x) (hu : Scale U (x+h))
    (hx : 0 < x) (hh : 0 < h) :
    Tendsto (fun m => (∑ j ∈ Finset.Ico (L m) (U m), (K m j : ℝ)) /
      ((U m - L m : ℕ):ℝ) / m) atTop (𝓝 (4*π*(x^2+x*h+h^2/3))) := by
  have h1 := cumulative law hu (by linarith)
  have h2 := cumulative law hl hx
  unfold Scale at hu hl
  have h3 := hu.sub hl
  rw [show x+h-x=h by ring] at h3
  have a := (h1.sub h2).div h3 hh.ne'
  rw [show (vol*(x+h)^3-vol*x^3)/h = 4*π*(x^2+x*h+h^2/3) by unfold vol; field_simp; ring] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),h3.eventually (lt_mem_nhds hh)] with m hm ha
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hltr : (L m:ℝ) < U m :=
    (div_lt_div_iff_of_pos_right (by positivity : 0 < √(m:ℝ))).mp (sub_pos.mp ha)
  have hlt : L m < U m := by exact_mod_cast hltr
  simp only [Pi.div_apply]
  rw [band_diff m _ _ hlt.le,Nat.cast_sub hlt.le,← sub_div,← sub_div,← sub_div]
  rw [div_div_div_cancel_right₀ (by positivity : √(m:ℝ) ≠ 0),div_right_comm]

/-- The two endpoint errors are small even if the width is just one mark. -/
theorem any_width {y : ℝ} (law : Discrepancy) (hl : Scale L x) (hu : Scale U y)
    (hx : 0 < x) (hy : 0 < y) (hlt : ∀ᶠ m in atTop, L m < U m) :
    Tendsto (fun m => (∑ j ∈ Finset.Ico (L m) (U m), (K m j : ℝ)) /
      ((U m - L m : ℕ):ℝ) / m) atTop (𝓝 (vol*(x^2+x*y+y^2))) := by
  let w := fun m => ((U m - L m : ℕ):ℝ)
  let e := fun m => ((F m (U m):ℝ)-vol*(U m:ℝ)^3)/m - ((F m (L m):ℝ)-vol*(L m:ℝ)^3)/m
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [sub_zero] using (count_error law hu hy).sub (count_error law hl hx)
  have herr : Tendsto (fun m => e m / w m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_zero_iff_abs_tendsto_zero e).mp he) (Eventually.of_forall (fun _ => abs_nonneg _))
    filter_upwards [hlt] with m hm
    have hw : 1 ≤ w m := by
      unfold w
      exact_mod_cast (show 1 ≤ U m - L m by omega)
    simp only [Function.comp_apply,abs_div]
    exact div_le_self (abs_nonneg _) (hw.trans (le_abs_self _))
  have hL := index_sq hl
  have hU := index_sq hu
  unfold Scale at hl hu
  have t := (((hL.add (hl.mul hu)).add hU).const_mul vol).add herr
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [hlt,eventually_gt_atTop (0:ℕ)] with m hm hp
  have hn : 0 < (m:ℝ) := by exact_mod_cast hp
  have hd : 0 < (U m:ℝ) - L m := sub_pos.mpr (by exact_mod_cast hm)
  simp only [e,w,band_diff m _ _ hm.le,Nat.cast_sub hm.le,div_mul_div_comm,
    ← sq,Real.sq_sqrt hn.le]
  field_simp
  ring

theorem quarter (law : Discrepancy) (disk : Projected.DiskLaw)
    (hj : Scale j x) (hx : 0 < x) :
    Tendsto (fun m => (K m (j m):ℝ)/m/4 -
      Real.log ((B m 0:ℝ)^Projected.N m (j m)/(B m 1:ℝ)^Projected.N m (j m)))
      atTop (𝓝 0) := by
  have a := ((single_mark law hj hx).div_const 4).sub
    (Projected.product_limit disk hx (index_sq hj) (eventual_size hj))
  rwa [show 4*π*x^2/4-π*x^2 = 0 by ring] at a

end
end R2D208.Native
