import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.NormedSpace.Pointwise
import Mathlib.Tactic.Abel

/-!
# The retained range comparison (212.7 and 212.7.1)

Work over the reals. The training design is an injective linear map X.
Its adjoint in Euclidean coordinates is its transpose. The held-out
design Z uses the same space of corrections. No numerical inverse is
taken here. The equivalence for X* X justifies the normal equations.
-/

namespace R2D212.Fit
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace

section Training

variable {C U : Type*}
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (X : C →ₗ[ℝ] U) (hX : Function.Injective X)

/-- Full column rank is inherited by the Gram operator. -/
theorem gram_injective (h : Function.Injective X) :
    Function.Injective ((LinearMap.adjoint X).comp X) := by
  intro v w hEq
  have hz : LinearMap.adjoint X (X (v - w)) = 0 := by
    change LinearMap.adjoint X (X v) = LinearMap.adjoint X (X w) at hEq
    rw [map_sub, map_sub, hEq, sub_self]
  have h0 : X (v - w) = 0 := by
    rw [← @inner_self_eq_zero ℝ, ← LinearMap.adjoint_inner_left, hz, inner_zero_left]
  exact h (sub_eq_zero.mp (by rwa [map_sub] at h0))

/-- The inverse of this equivalence is the Gram inverse in (212.15). -/
def gramEquiv : C ≃ₗ[ℝ] C :=
  LinearEquiv.ofInjectiveEndo ((LinearMap.adjoint X).comp X) (gram_injective X hX)

/-- L = (X* X)⁻¹ X*. -/
def solve : U →ₗ[ℝ] C :=
  (gramEquiv X hX).symm.toLinearMap.comp (LinearMap.adjoint X)

theorem normal_equation (r : U) :
    LinearMap.adjoint X (X (solve X hX r)) = LinearMap.adjoint X r :=
  (gramEquiv X hX).apply_symm_apply (LinearMap.adjoint X r)

theorem solve_design (v : C) : solve X hX (X v) = v :=
  (gramEquiv X hX).symm_apply_apply v

theorem residual_orthogonal (r : U) (v : C) :
    ⟪r - X (solve X hX r), X v⟫_ℝ = 0 := by
  rw [← LinearMap.adjoint_inner_left, map_sub, normal_equation, sub_self, inner_zero_left]

/-- Changing the fitted correction increases the squared residual by a
nonnegative term, exactly. -/
theorem least_squares_decomposition (r : U) (v : C) :
    ‖r - X v‖ ^ 2 =
      ‖r - X (solve X hX r)‖ ^ 2 + ‖X (v - solve X hX r)‖ ^ 2 := by
  have h := norm_sub_sq_eq_norm_sq_add_norm_sq_real
    (residual_orthogonal X hX r (v - solve X hX r))
  have e : r - X (solve X hX r) - X (v - solve X hX r) = r - X v := by
    rw [map_sub]
    abel
  simpa only [e, pow_two] using h

theorem least_squares_minimum (r : U) (v : C) :
    ‖r - X (solve X hX r)‖ ^ 2 ≤ ‖r - X v‖ ^ 2 := by
  rw [least_squares_decomposition X hX r v]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem least_squares_unique (r : U) (v : C) :
    ‖r - X v‖ ^ 2 = ‖r - X (solve X hX r)‖ ^ 2 ↔ v = solve X hX r := by
  rw [least_squares_decomposition X hX r v, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    ← map_zero X, hX.eq_iff, sub_eq_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Z : C →ₗ[ℝ] V)

/-- Apply the training adjustment to the withheld rows. This function
gives y on residuals and d_V on responses. -/
def retained (u : U) (v : V) : V := v - Z (solve X hX u)

/-- Fit the correction anew at each parameter a. -/
def refit (rU sU : U) (rV sV : V) (a : ℝ) : V :=
  (rV - a • sV) - Z (solve X hX (rU - a • sU))

theorem refit_affine (rU sU : U) (rV sV : V) (a : ℝ) :
    refit X hX Z rU sU rV sV a =
      retained X hX Z rU rV - a • retained X hX Z sU sV := by
  simp only [refit, retained, map_sub, map_smul, smul_sub]
  abel

theorem refit_difference (rU sU : U) (rV sV : V) (a b : ℝ) :
    refit X hX Z rU sU rV sV a - refit X hX Z rU sU rV sV b =
      (b - a) • retained X hX Z sU sV := by
  rw [refit_affine, refit_affine, sub_smul]
  abel

theorem distinguish_iff (rU sU : U) (rV sV : V) {a b : ℝ} (hab : a ≠ b) :
    refit X hX Z rU sU rV sV a ≠ refit X hX Z rU sU rV sV b ↔
      retained X hX Z sU sV ≠ 0 := by
  rw [← sub_ne_zero, refit_difference, Ne, smul_eq_zero, or_iff_right (sub_ne_zero.mpr hab.symm)]

theorem absorbed (v : C) : retained X hX Z (X v) (Z v) = 0 := by
  rw [retained, solve_design, sub_self]

/-- If the training response lies in the range of X, disappearance
is equivalent to a common correction fitting *both* lists of rows. -/
theorem common_correction_iff (sU : U) (sV : V) (hs : ∃ v, X v = sU) :
    retained X hX Z sU sV = 0 ↔ ∃ v, X v = sU ∧ Z v = sV := by
  constructor
  · rintro he
    obtain ⟨v, rfl⟩ := hs
    rw [retained, solve_design, sub_eq_zero] at he
    exact ⟨v, rfl, he.symm⟩
  · rintro ⟨v, rfl, rfl⟩
    exact absorbed X hX Z v

end Training

section Resolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem separation (y d : V) (a b : ℝ) :
    dist (y - a • d) (y - b • d) = |a - b| * ‖d‖ := by
  rw [dist_eq_norm, show y - a • d - (y - b • d) = (b - a) • d by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_sub_comm]

theorem closed_balls_iff (y d : V) (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Disjoint (Metric.closedBall (y - a • d) δ) (Metric.closedBall (y - b • d) δ) ↔
      2 * δ < |a - b| * ‖d‖ := by
  rw [disjoint_closedBall_closedBall_iff hδ hδ, separation, two_mul]

end Resolution

section RootMeanSquare

variable {ι : Type*} [Fintype ι]

def rms (v : EuclideanSpace ℝ ι) : ℝ :=
  ‖v‖ / Real.sqrt (Fintype.card ι)

theorem rms_formula (v : EuclideanSpace ℝ ι) :
    rms v = Real.sqrt ((∑ i, (v i)^2) / (Fintype.card ι : ℝ)) := by
  rw [rms, Real.sqrt_div' _ (Nat.cast_nonneg _), EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

def errorBall (v : EuclideanSpace ℝ ι) (δ : ℝ) :=
  {u | rms (u - v) ≤ δ}

variable [Nonempty ι]

theorem errorBall_eq (v : EuclideanSpace ℝ ι) (δ : ℝ) :
    errorBall v δ = Metric.closedBall v (δ * Real.sqrt (Fintype.card ι)) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  ext u
  rw [errorBall, Set.mem_setOf_eq, rms, div_le_iff₀ (Real.sqrt_pos.mpr hn),
    Metric.mem_closedBall, dist_eq_norm]

/-- Corollary 212.7.1 with the manuscript's exact root-mean-square
normalization. At equality the two closed error sets still meet. -/
theorem rms_resolution (y d : EuclideanSpace ℝ ι) (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Disjoint (errorBall (y - a • d) δ) (errorBall (y - b • d) δ) ↔
      2 * δ < |a - b| * rms d := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp := Real.sqrt_pos.mpr hn
  rw [errorBall_eq, errorBall_eq, closed_balls_iff _ _ _ _ (mul_nonneg hδ hp.le),
    rms, ← mul_div_assoc, lt_div_iff₀ hp, mul_assoc]

/-- The complete train/refit/compare criterion, with no prescribed
least-squares map supplied as a hypothesis. -/
theorem refit_resolution {C U : Type*}
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (X : C →ₗ[ℝ] U) (hX : Function.Injective X) (Z : C →ₗ[ℝ] EuclideanSpace ℝ ι)
    (rU sU : U) (rV sV : EuclideanSpace ℝ ι) (a b : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Disjoint (errorBall (refit X hX Z rU sU rV sV a) δ)
             (errorBall (refit X hX Z rU sU rV sV b) δ) ↔
      2 * δ < |a - b| * rms (retained X hX Z sU sV) := by
  rw [refit_affine, refit_affine, rms_resolution _ _ _ _ hδ]

end RootMeanSquare

end
end R2D212.Fit
