import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! R²D Addendum 200. Native finite counts and log comparison.
The receiving-count limit is an explicit hypothesis inherited from
Addenda 198–199; the physical horizon mapping is not a project axiom. -/
open Filter Topology
open scoped BigOperators
namespace R2D200

def W (m j : ℕ) : ℝ := (Nat.choose (2*m) j : ℝ)

theorem W_pos (m j : ℕ) (hj : j ≤ 2*m) : 0 < W m j := by
  unfold W
  exact_mod_cast Nat.choose_pos hj

theorem adjacent_cross (m j : ℕ) (hj : j ≤ 2*m) :
    W m (j+1) * ((j:ℝ)+1) = W m j * (2*(m:ℝ)-j) := by
  have h := Nat.choose_succ_right_eq (2*m) j
  have hc := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast [Nat.cast_sub hj] at hc
  exact hc

theorem adjacent_ratio (m j : ℕ) (hj : j < 2*m) :
    W m j / W m (j+1) = ((j:ℝ)+1)/(2*(m:ℝ)-j) := by
  have hp := W_pos m (j+1) (by omega)
  have hd : 0 < 2*(m:ℝ)-j := by
    have hh : (j:ℝ) < (2*m:ℕ) := by exact_mod_cast hj
    push_cast at hh
    linarith
  apply (div_eq_div_iff hp.ne' hd.ne').2
  linarith [adjacent_cross m j hj.le]

theorem elementary_ratio (m : ℕ) (hm : 0 < m) :
    W m m / W m (m+1) = 1 + 1/(m:ℝ) := by
  rw [adjacent_ratio m m (by omega)]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show 2*(m:ℝ)-m = m by ring, add_div, div_self hm']

theorem reciprocal_ratio (m j : ℕ) (hj : 0 < j) (hjm : j < 2*m) :
    W m j ^ 2 / (W m (j-1) * W m (j+1)) =
      (1 + 1/(j:ℝ)) * (1 + 1/(2*(m:ℝ)-j)) := by
  have h1 := adjacent_ratio m j hjm
  have h2 := adjacent_ratio m (j-1) (by omega)
  have hstep : j-1+1 = j := by omega
  rw [hstep, Nat.cast_sub (by omega : 1 ≤ j)] at h2
  push_cast at h2
  have hA := W_pos m (j-1) (by omega)
  have hB := W_pos m j (by omega)
  have hC := W_pos m (j+1) (by omega)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hd : 0 < 2*(m:ℝ)-j := by
    have hh : (j:ℝ) < (2*m:ℕ) := by exact_mod_cast hjm
    push_cast at hh
    linarith
  have hrev : W m j / W m (j-1) = (2*(m:ℝ)-j+1)/j := by
    apply (div_eq_div_iff hA.ne' hj'.ne').2
    have hcross := (div_eq_div_iff hB.ne' (by linarith : 2*(m:ℝ)-((j:ℝ)-1) ≠ 0)).1 h2
    nlinarith
  calc
    _ = (W m j / W m (j-1)) * (W m j / W m (j+1)) := by
      field_simp
      ring
    _ = _ := by
      rw [hrev, h1]
      field_simp
      ring

noncomputable def unitLog (m : ℝ) : ℝ := Real.log (1+1/m)

theorem elementary_log (m : ℕ) (hm : 0 < m) :
    Real.log (W m m / W m (m+1)) = unitLog m := by
  rw [elementary_ratio m hm, unitLog]

theorem unit_log_bounds (m : ℝ) (hm : 0 < m) :
    1/(m+1) ≤ unitLog m ∧ unitLog m ≤ 1/m := by
  unfold unitLog
  have hp : 0 < 1+1/m := by positivity
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hp
    have heq : 1-(1+1/m)⁻¹ = 1/(m+1) := by
      field_simp
    linarith
  · linarith [Real.log_le_sub_one_of_pos hp]

theorem scaled_unit_bounds (m : ℝ) (hm : 0 < m) :
    m/(m+1) ≤ m*unitLog m ∧ m*unitLog m ≤ 1 := by
  obtain ⟨hl, hu⟩ := unit_log_bounds m hm
  constructor
  · simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hl hm.le
  · have h := mul_le_mul_of_nonneg_left hu hm.le
    rwa [mul_one_div_cancel hm.ne'] at h

theorem unit_limit : Tendsto (fun m : ℕ => (m:ℝ)*unitLog m) atTop (𝓝 1) := by
  simpa [unitLog, Function.comp_def] using
    (Real.tendsto_mul_log_one_plus_div_atTop 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Actual integer product domains, retaining the common reference owner. -/
def ownerPlus (a b n total : ℕ) : ℕ := a^n * b^(total-n)
def ownerRef (b total : ℕ) : ℕ := b^total

theorem owner_cross (a b n total : ℕ) (hn : n ≤ total) :
    ownerPlus a b n total * b^n = a^n * ownerRef b total := by
  unfold ownerPlus ownerRef
  rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

theorem owner_ratio (a b n total : ℕ) (hb : 0 < b) (hn : n ≤ total) :
    (ownerPlus a b n total : ℝ) / (ownerRef b total : ℝ) =
      ((a:ℝ)/b)^n := by
  have h : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold ownerPlus ownerRef
  push_cast
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ h) (pow_ne_zero _ h)).2
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]

theorem log_power_ratio (a b : ℝ) (n : ℕ) :
    Real.log ((a/b)^n) = (n:ℝ)*Real.log (a/b) := by
  exact Real.log_pow _ _

noncomputable def nativeLog (m n : ℕ) : ℝ :=
  (n:ℝ)*unitLog m

theorem native_product (m n total : ℕ) (hm : 0 < m) (hn : n ≤ total) :
    Real.log ((ownerPlus (Nat.choose (2*m) m) (Nat.choose (2*m) (m+1)) n total : ℝ) /
      (ownerRef (Nat.choose (2*m) (m+1)) total : ℝ)) = nativeLog m n := by
  rw [owner_ratio _ _ _ _ (Nat.choose_pos (by omega)) hn, log_power_ratio]
  change (n:ℝ)*Real.log (W m m / W m (m+1)) = _
  rw [elementary_log m hm, nativeLog]

theorem native_bounds (m n : ℕ) (hm : 0 < m) :
    (m:ℝ)/(m+1)*((n:ℝ)/m) ≤ nativeLog m n ∧
      nativeLog m n ≤ (n:ℝ)/m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hu⟩ := unit_log_bounds m hm'
  unfold nativeLog
  constructor
  · have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    convert hh using 1
    field_simp
    ring
  · simpa [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : 0 ≤ (n:ℝ))

theorem native_factorization (m n : ℕ) (hm : 0 < m) :
    nativeLog m n = ((n:ℝ)/m)*((m:ℝ)*unitLog m) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold nativeLog
  field_simp
  ring

/-- Abstract receiving limit: no geometric convergence is silently assumed. -/
theorem native_limit (N : ℕ → ℕ) (P : ℝ)
    (hP : Tendsto (fun m : ℕ => (N m : ℝ)/m) atTop (𝓝 P)) :
    Tendsto (fun m : ℕ => nativeLog m (N m)) atTop (𝓝 P) := by
  have h := hP.mul unit_limit
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (native_factorization m (N m) hm).symm

theorem native_difference_limit (N M : ℕ → ℕ) (P Q : ℝ)
    (hP : Tendsto (fun m : ℕ => (N m : ℝ)/m) atTop (𝓝 P))
    (hQ : Tendsto (fun m : ℕ => (M m : ℝ)/m) atTop (𝓝 Q)) :
    Tendsto (fun m => nativeLog m (N m) - nativeLog m (M m)) atTop (𝓝 (P-Q)) :=
  (native_limit N P hP).sub (native_limit M Q hQ)

noncomputable def reciprocalLog (m k : ℝ) : ℝ :=
  (Real.log (1+1/(m+k)) + Real.log (1+1/(m-k)))/2

theorem reciprocal_center (m : ℝ) : reciprocalLog m 0 = unitLog m := by
  unfold reciprocalLog unitLog
  simp

theorem reciprocal_log_exact (m j : ℕ) (hj : 0 < j) (hjm : j < 2*m) :
    Real.log (W m j ^ 2 / (W m (j-1) * W m (j+1)))/2 =
      reciprocalLog m ((j:ℝ)-m) := by
  rw [reciprocal_ratio m j hj hjm]
  have h1 : 0 < (j:ℝ) := by exact_mod_cast hj
  have h2 : 0 < 2*(m:ℝ)-j := by
    have hh : (j:ℝ) < (2*m:ℕ) := by exact_mod_cast hjm
    push_cast at hh
    linarith
  rw [Real.log_mul (by positivity) (by positivity)]
  unfold reciprocalLog
  congr 2 <;> ring

theorem reciprocal_bounds (m k : ℝ) (h : |k| < m) :
    m/(m+|k|+1) ≤ m*reciprocalLog m k ∧
      m*reciprocalLog m k ≤ m/(m-|k|) := by
  have hm : 0 < m := lt_of_le_of_lt (abs_nonneg k) h
  have h₁ : 0 < m+k := by linarith [neg_abs_le k]
  have h₂ : 0 < m-k := by linarith [le_abs_self k]
  obtain ⟨l₁,u₁⟩ := unit_log_bounds (m+k) h₁
  obtain ⟨l₂,u₂⟩ := unit_log_bounds (m-k) h₂
  have a₁ : 1/(m+|k|+1) ≤ 1/(m+k+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [le_abs_self k]
  have a₂ : 1/(m+|k|+1) ≤ 1/(m-k+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith [neg_abs_le k]
  have b₁ : 1/(m+k) ≤ 1/(m-|k|) := by
    apply one_div_le_one_div_of_le (by linarith)
    linarith [neg_abs_le k]
  have b₂ : 1/(m-k) ≤ 1/(m-|k|) := by
    apply one_div_le_one_div_of_le (by linarith)
    linarith [le_abs_self k]
  have hlow : 1/(m+|k|+1) ≤ reciprocalLog m k := by
    unfold reciprocalLog unitLog at *
    linarith
  have hhigh : reciprocalLog m k ≤ 1/(m-|k|) := by
    unfold reciprocalLog unitLog at *
    linarith
  constructor
  · simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hlow hm.le
  · simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hhigh hm.le

theorem reciprocal_sum_bounds {ι : Type*} (S : Finset ι) (m b : ℝ)
    (hb : 0 ≤ b) (hm : b < m) (k : ι → ℝ) (hk : ∀ i ∈ S, |k i| ≤ b) :
    ((S.card:ℝ)/m)*(m/(m+b+1)) ≤ ∑ i ∈ S, reciprocalLog m (k i) ∧
      (∑ i ∈ S, reciprocalLog m (k i)) ≤ ((S.card:ℝ)/m)*(m/(m-b)) := by
  classical
  have hm' : 0 < m := lt_of_le_of_lt hb hm
  have lower : ∀ i ∈ S, 1/(m+b+1) ≤ reciprocalLog m (k i) := by
    intro i hi
    have hl := (reciprocal_bounds m (k i) ((hk i hi).trans_lt hm)).1
    have hh : 1/(m+b+1) ≤ 1/(m+|k i|+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [hk i hi])
    have hstep : 1/(m+|k i|+1) ≤ reciprocalLog m (k i) := by
      apply le_of_mul_le_mul_left _ hm'
      simpa [mul_div_assoc] using hl
    exact hh.trans hstep
  have upper : ∀ i ∈ S, reciprocalLog m (k i) ≤ 1/(m-b) := by
    intro i hi
    have hu := (reciprocal_bounds m (k i) ((hk i hi).trans_lt hm)).2
    have hh : 1/(m-|k i|) ≤ 1/(m-b) :=
      one_div_le_one_div_of_le (by linarith) (by linarith [hk i hi])
    have hstep : reciprocalLog m (k i) ≤ 1/(m-|k i|) := by
      apply le_of_mul_le_mul_left _ hm'
      simpa [mul_div_assoc] using hu
    exact hstep.trans hh
  have hL := Finset.sum_le_sum lower
  have hU := Finset.sum_le_sum upper
  simp only [Finset.sum_const, nsmul_eq_mul] at hL hU
  constructor
  · convert hL using 1
    field_simp
  · convert hU using 1
    field_simp

/-- Uniform reciprocal transfer when the normalized bound is sublinear.
The two explicit endpoint limits express that common resolution test. -/
theorem reciprocal_sum_limit {ι : Type*} (S : ℕ → Finset ι) (k : ℕ → ι → ℝ)
    (b : ℕ → ℝ) (P : ℝ)
    (hP : Tendsto (fun m : ℕ => ((S m).card:ℝ)/m) atTop (𝓝 P))
    (hb : ∀ᶠ m in atTop, 0 ≤ b m ∧ b m < (m:ℝ) ∧
      ∀ i ∈ S m, |k m i| ≤ b m)
    (hL : Tendsto (fun m : ℕ => (m:ℝ)/(m+b m+1)) atTop (𝓝 1))
    (hU : Tendsto (fun m : ℕ => (m:ℝ)/(m-b m)) atTop (𝓝 1)) :
    Tendsto (fun m => ∑ i ∈ S m, reciprocalLog m (k m i)) atTop (𝓝 P) := by
  have hl := hP.mul hL
  have hu := hP.mul hU
  simp only [mul_one] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hb] with m hm
    exact (reciprocal_sum_bounds (S m) m (b m) hm.1 hm.2.1 (k m) hm.2.2).1
  · filter_upwards [hb] with m hm
    exact (reciprocal_sum_bounds (S m) m (b m) hm.1 hm.2.1 (k m) hm.2.2).2

theorem reciprocal_sublinear_limit {ι : Type*} (S : ℕ → Finset ι) (k : ℕ → ι → ℝ)
    (b : ℕ → ℝ) (P : ℝ)
    (hP : Tendsto (fun m : ℕ => ((S m).card:ℝ)/m) atTop (𝓝 P))
    (hb : ∀ᶠ m in atTop, 0 ≤ b m ∧ b m < (m:ℝ) ∧
      ∀ i ∈ S m, |k m i| ≤ b m)
    (hs : Tendsto (fun m : ℕ => b m/(m:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ i ∈ S m, reciprocalLog m (k m i)) atTop (𝓝 P) := by
  have hi : Tendsto (fun m : ℕ => (1:ℝ)/m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun m : ℕ => 1 + b m/(m:ℝ) + 1/m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hs).add hi
  have hu : Tendsto (fun m : ℕ => 1 - b m/(m:ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hs
  have hl' := hl.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hu' := hu.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  simp only [inv_one] at hl' hu'
  apply reciprocal_sum_limit S k b P hP hb
  · apply hl'.congr'
    filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with m hm hp
    have hp' : 0 < (m:ℝ) := by exact_mod_cast hp
    have hden : 0 < (m:ℝ)+b m+1 := by linarith [hm.1]
    field_simp
  · apply hu'.congr'
    filter_upwards [hb, eventually_gt_atTop (0:ℕ)] with m hm hp
    have hp' : 0 < (m:ℝ) := by exact_mod_cast hp
    have hden : 0 < (m:ℝ)-b m := by linarith [hm.2.1]
    field_simp

theorem copied_comparison (m n p : ℕ) :
    nativeLog m (p*n) = (p:ℝ)*nativeLog m n := by
  unfold nativeLog
  push_cast
  ring

theorem copied_limit (N : ℕ → ℕ) (P : ℝ) (p : ℕ)
    (hP : Tendsto (fun m : ℕ => (N m : ℝ)/m) atTop (𝓝 P)) :
    Tendsto (fun m => nativeLog m (p*N m)) atTop (𝓝 ((p:ℝ)*P)) := by
  simpa only [copied_comparison] using (native_limit N P hP).const_mul (p:ℝ)

/-- Coordinatewise admissibility and replacement stability imply
rectangular compatibility, not an assumed generative independence. -/
theorem rectangularity {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (C : Set (ι → β)) (hne : C.Nonempty)
    (hreplace : ∀ x ∈ C, ∀ i : ι, ∀ y ∈ C, Function.update x i (y i) ∈ C)
    (t : ι → β) (ht : ∀ i, ∃ y ∈ C, y i = t i) : t ∈ C := by
  classical
  have aux : ∀ S : Finset ι, ∃ x ∈ C, ∀ i ∈ S, x i = t i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x,hx,hS⟩ := ih
      obtain ⟨y,hy,he⟩ := ht i
      refine ⟨Function.update x i (y i), hreplace x hx i y hy, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simpa using he
      · have hji : j ≠ i := by
          intro h
          exact hi (h ▸ hjS)
        simpa [Function.update_of_ne hji] using hS j hjS
  obtain ⟨x,hx,hxall⟩ := aux Finset.univ
  have heq : x = t := funext fun i => hxall i (Finset.mem_univ i)
  simpa [heq] using hx

theorem diagonal_vs_product (a : ℕ) :
    Fintype.card (Fin a × Fin a) = a*a ∧
    Fintype.card (Fin a) = a := by simp

theorem horizon_quarter (A P ell : ℝ) (he : ell ≠ 0)
    (h : A = 4*ell^2*P) : P = A/(4*ell^2) := by
  rw [h]
  field_simp

end R2D200
