import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Part I, Appendix A.3 • Positive counts and their logarithmic readings

In this module W and Θ stand for a native count and an enclosing count
conditioned on the same local classification. Finite counts are cast into ℝ.
The ratio K can be fractional. All interpretive logarithmic identities require
positive arguments, even though Lean's real logarithm is a total function.

The algebra does not impose a realization postulate. In particular a change
of enclosing compatibility does not itself prescribe the observed occupations.
-/

set_option autoImplicit false

noncomputable section
namespace R2D.PartI.Readings

/-! ## A.3, Theorems 5–9 -/

def entropy (W : ℝ) : ℝ := Real.log W
def K (W Θ : ℝ) : ℝ := Θ / W
def possibility (W Θ : ℝ) : ℝ := Real.log (K W Θ)
def deltaP (Ki Kk : ℝ) : ℝ := Real.log Kk - Real.log Ki

/-- Theorem 5. The product comes from unrestricted compatible composition.
No independence condition is inferred from separate multiplicities. -/
theorem log_composition {ι : Type*} (s : Finset ι) (W : ι → ℝ)
    (hW : ∀ i ∈ s, 0 < W i) :
    entropy (∏ i ∈ s, W i) = ∑ i ∈ s, entropy (W i) :=
  Real.log_prod s W (fun i hi => (hW i hi).ne')

/-- Theorem 6. A difference of two entropy readings across a boundary. -/
theorem possibility_sub {W Θ : ℝ} (hW : 0 < W) (hΘ : 0 < Θ) :
    possibility W Θ = entropy Θ - entropy W :=
  Real.log_div hΘ.ne' hW.ne'

theorem deltaP_ratio {Ki Kk : ℝ} (hi : 0 < Ki) (hk : 0 < Kk) :
    deltaP Ki Kk = Real.log (Kk / Ki) :=
  (Real.log_div hk.ne' hi.ne').symm

/-- Theorem 7. The two local factors cancel from the enclosing comparison. -/
theorem directional_identity {Wi Wk Θi Θk : ℝ}
    (hi : 0 < Wi) (hk : 0 < Wk) (hΘi : 0 < Θi) (hΘk : 0 < Θk) :
    (entropy Wk - entropy Wi) + deltaP (K Wi Θi) (K Wk Θk) = Real.log (Θk / Θi) := by
  change (entropy Wk - entropy Wi) + (possibility Wk Θk - possibility Wi Θi) = _
  rw [possibility_sub hk hΘk, possibility_sub hi hΘi, Real.log_div hΘk.ne' hΘi.ne']
  unfold entropy
  ring

/-- Theorem 8, both implications. -/
theorem uniform_iff {Ki Kk : ℝ} (hi : 0 < Ki) (hk : 0 < Kk) :
    deltaP Ki Kk = 0 ↔ Kk = Ki := by
  unfold deltaP
  rw [sub_eq_zero]
  exact ⟨fun h => Real.log_injOn_pos hk hi h, congrArg Real.log⟩

/-- Local variation of K controls the sign of the possibility difference. -/
theorem deltaP_pos_iff {Ki Kk : ℝ} (hi : 0 < Ki) (hk : 0 < Kk) :
    0 < deltaP Ki Kk ↔ Ki < Kk :=
  sub_pos.trans (Real.log_lt_log_iff hi hk)

/-- Theorem 9, one term. Reconstruction by addition also requires a partition. -/
theorem compatible_recovered {W Θ : ℝ} (hW : 0 < W) (hΘ : 0 < Θ) :
    W * Real.exp (possibility W Θ) = Θ := by
  unfold possibility K
  rw [Real.exp_log (div_pos hΘ hW), mul_div_cancel₀ _ hW.ne']

/-- Theorem 9, logarithmic rewriting of a previously established partition sum.
Use the positive support as s if some enclosing fibers are empty. -/
theorem reconstruct {ι : Type*} (s : Finset ι) (W Θ : ι → ℝ) {total : ℝ}
    (partition : total = ∑ i ∈ s, Θ i)
    (hW : ∀ i ∈ s, 0 < W i) (hΘ : ∀ i ∈ s, 0 < Θ i) :
    total = ∑ i ∈ s, W i * Real.exp (possibility (W i) (Θ i)) := by
  rw [partition]
  exact Finset.sum_congr rfl (fun i hi => (compatible_recovered (hW i hi) (hΘ i hi)).symm)

/-! ## A.3, Theorems 11 and 12 -/

/-- A finite path with m edges visits positions 0 through m.
No value of v outside that segment enters the statement. -/
theorem telescope_ratio (m : ℕ) (v : ℕ → ℝ) (hv : ∀ j ≤ m, 0 < v j) :
    (∏ j ∈ Finset.range m, v (j + 1) / v j) = v m / v 0 := by
  induction m with
  | zero =>
    rw [Finset.prod_range_zero, div_self (hv 0 le_rfl).ne']
  | succ m ih =>
    have hm : 0 < v m := hv m (Nat.le_succ m)
    rw [Finset.prod_range_succ, ih (fun j hj => hv j (Nat.le_succ_of_le hj))]
    rw [mul_comm, div_mul_div_cancel₀ hm.ne']

/-- Theorem 11. A return of the local classification closes the native
multiplicity ratios and the sum of the entropy differences. This already
holds for a local return, before any compatibility with an enclosing event. -/
theorem native_closure {ι : Type*} (m : ℕ) (x : ℕ → ι) (W : ι → ℝ)
    (hW : ∀ j ≤ m, 0 < W (x j)) (returns : x m = x 0) :
    (∏ j ∈ Finset.range m, W (x (j + 1)) / W (x j)) = 1 ∧
    (∑ j ∈ Finset.range m, (entropy (W (x (j + 1))) - entropy (W (x j)))) = 0 := by
  constructor
  · calc
      _ = W (x m) / W (x 0) := telescope_ratio m (fun j => W (x j)) hW
      _ = 1 := by rw [returns, div_self (hW 0 (Nat.zero_le m)).ne']
  · calc
      _ = entropy (W (x m)) - entropy (W (x 0)) :=
        Finset.sum_range_sub (fun j => entropy (W (x j))) m
      _ = 0 := by rw [returns, sub_self]

/-- A list of intermediate states, with the first state repeated at the
terminal index. Only indices 0 through middle.length + 1 are used below. -/
def returnAt {ι : Type*} (start : ι) (middle : List ι) (j : ℕ) : ι :=
  (start :: middle).getD j start

/-- Theorem 11 directly for natural multiplicities on an arbitrary finite
list of visited local states. Positivity is needed only at visited states. -/
theorem list_closure {ι : Type*} (start : ι) (middle : List ι) (W : ι → ℕ)
    (hW : ∀ i ∈ start :: middle, 0 < W i) :
    let v := fun j => (W (returnAt start middle j) : ℝ)
    (∏ j ∈ Finset.range (middle.length + 1), v (j + 1) / v j) = 1 ∧
    (∑ j ∈ Finset.range (middle.length + 1), (entropy (v (j + 1)) - entropy (v j))) = 0 := by
  apply native_closure (middle.length + 1) (returnAt start middle) (fun i => (W i : ℝ))
  · intro j _
    apply Nat.cast_pos.mpr
    apply hW
    unfold returnAt
    rw [List.getD_eq_getElem?_getD]
    cases h : (start :: middle)[j]? with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_of_getElem? h
  · simp [returnAt]

/-- Theorem 12. The outward leg goes i → k in H, the return goes k → i in L.
The order of the four inputs is iH, kH, iL, kL. -/
theorem asymmetric_ratio {iH kH iL kL : ℝ}
    (hiH : 0 < iH) (hkH : 0 < kH) (hiL : 0 < iL) (hkL : 0 < kL) :
    deltaP iH kH + deltaP kL iL = Real.log ((kH * iL) / (iH * kL)) := by
  rw [Real.log_div (mul_pos hkH hiL).ne' (mul_pos hiH hkL).ne',
    Real.log_mul hkH.ne' hiL.ne', Real.log_mul hiH.ne' hkL.ne']
  unfold deltaP
  ring

theorem possibility_closes_iff {iH kH iL kL : ℝ}
    (hiH : 0 < iH) (hkH : 0 < kH) (hiL : 0 < iL) (hkL : 0 < kL) :
    deltaP iH kH + deltaP kL iL = 0 ↔ kH * iL = iH * kL := by
  have ha := mul_pos hkH hiL
  have hb := mul_pos hiH hkL
  rw [asymmetric_ratio hiH hkH hiL hkL, ← deltaP_ratio hb ha]
  exact uniform_iff hb ha

/-- A witness for Theorem 12. The native counts 2 and 3 return to 2.
The enclosing extensions on the outward leg are 1 and 2, and on the
return leg both are 1. The positivity of the net change is proved exactly. -/
theorem asymmetric_witness :
    (entropy 3 - entropy 2) + (entropy 2 - entropy 3) = 0 ∧
    0 < deltaP 1 2 + deltaP 1 1 := by
  constructor
  · ring
  · rw [(uniform_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)).mpr rfl,
      add_zero]
    exact (deltaP_pos_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-! ## A.3, Theorem 14 -/

def efficiency (high low : ℝ) : ℝ := low / high
def loss (high low : ℝ) : ℝ := -Real.log (efficiency high low)

/-- The orientation is an explicit premise on positive opposed-leg counts. -/
theorem oriented_efficiency {high low : ℝ} (hl : 0 < low) (horient : low ≤ high) :
    0 < efficiency high low ∧ efficiency high low ≤ 1 :=
  ⟨div_pos hl (hl.trans_le horient), (div_le_one (hl.trans_le horient)).mpr horient⟩

theorem loss_ratio {high low : ℝ} (hh : 0 < high) (hl : 0 < low) :
    loss high low = Real.log (high / low) := by
  unfold loss efficiency
  rw [Real.log_div hl.ne' hh.ne', Real.log_div hh.ne' hl.ne', neg_sub]

/-- Theorem 14. Nonnegativity comes from the orientation. The equality
and strict cases identify precisely the two possibilities for the counts. -/
theorem occurrence_loss {high low : ℝ} (hl : 0 < low) (horient : low ≤ high) :
    0 ≤ loss high low ∧
    (loss high low = 0 ↔ efficiency high low = 1) ∧
    (loss high low = 0 ↔ low = high) ∧
    (0 < loss high low ↔ 0 < efficiency high low ∧ efficiency high low < 1) ∧
    (0 < loss high low ↔ low < high) := by
  have hh := hl.trans_le horient
  obtain ⟨hpos, hle⟩ := oriented_efficiency hl horient
  have hz : loss high low = 0 ↔ efficiency high low = 1 := by
    unfold loss
    rw [neg_eq_zero]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero hpos, fun h => by rw [h, Real.log_one]⟩
  have hp : 0 < loss high low ↔ efficiency high low < 1 := by
    unfold loss
    rw [neg_pos, Real.log_neg_iff hpos]
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle), hz,
    hz.trans (div_eq_one_iff_eq hh.ne'), hp.trans (and_iff_right hpos).symm,
    hp.trans (div_lt_one hh)⟩

/-! ## A.3, Theorem 15 -/

/-- Definition 37. Index 0 here represents the starting boundary n. The
chain has m adjacent ratios and ends at N = n + m. -/
def imbalance (lambdaStart lambdaEnd : ℝ) (m : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  Real.log (|lambdaEnd| / |lambdaStart|) - ∑ j ∈ Finset.range m, Real.log (ρ j)

/-- No joint recurrence-comparison domain is needed for the product form. -/
theorem imbalance_product {lambdaStart lambdaEnd : ℝ} (m : ℕ) (ρ : ℕ → ℝ)
    (hs : lambdaStart ≠ 0) (he : lambdaEnd ≠ 0) (hr : ∀ j < m, 0 < ρ j) :
    imbalance lambdaStart lambdaEnd m ρ =
      Real.log ((|lambdaEnd| / |lambdaStart|) / ∏ j ∈ Finset.range m, ρ j) := by
  have hp : 0 < |lambdaEnd| / |lambdaStart| := div_pos (abs_pos.mpr he) (abs_pos.mpr hs)
  have hn : ∀ j ∈ Finset.range m, ρ j ≠ 0 :=
    fun j hj => (hr j (Finset.mem_range.mp hj)).ne'
  rw [Real.log_div hp.ne' (Finset.prod_ne_zero_iff.mpr hn), Real.log_prod _ _ hn]
  rfl

/-- A common counting domain is represented by a single sequence N of
positive counts. Every adjacent comparison must use that same sequence. -/
theorem common_domain_ratio (m : ℕ) (ρ N : ℕ → ℝ)
    (hN : ∀ j ≤ m, 0 < N j) (same : ∀ j < m, ρ j = N (j + 1) / N j) :
    (∏ j ∈ Finset.range m, ρ j) = N m / N 0 := by
  calc
    _ = ∏ j ∈ Finset.range m, N (j + 1) / N j :=
      Finset.prod_congr rfl (fun j hj => same j (Finset.mem_range.mp hj))
    _ = N m / N 0 := telescope_ratio m N hN

theorem imbalance_common_domain {lambdaStart lambdaEnd : ℝ} (m : ℕ) (ρ N : ℕ → ℝ)
    (hs : lambdaStart ≠ 0) (he : lambdaEnd ≠ 0)
    (hN : ∀ j ≤ m, 0 < N j) (same : ∀ j < m, ρ j = N (j + 1) / N j) :
    imbalance lambdaStart lambdaEnd m ρ =
      Real.log (|lambdaEnd| / |lambdaStart|) - Real.log (N m / N 0) := by
  have hr (j : ℕ) (hj : j < m) : 0 < ρ j := by
    rw [same j hj]
    exact div_pos (hN _ hj) (hN _ hj.le)
  rw [imbalance_product m ρ hs he hr, common_domain_ratio m ρ N hN same]
  exact Real.log_div (div_pos (abs_pos.mpr he) (abs_pos.mpr hs)).ne'
    (div_pos (hN _ le_rfl) (hN _ (Nat.zero_le m))).ne'

end R2D.PartI.Readings
end
