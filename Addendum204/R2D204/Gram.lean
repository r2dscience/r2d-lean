import R2D204.Quadratic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Addendum 204. Positive Gram forms on finite lists of comparison marks

An integer combination is evaluated inside the original additive group.
For rational coefficients clear one common denominator. Density extends the
inequality to real coefficients without assuming real multiples of the marks.
-/

namespace R2D204.Quadratic

variable {A ι : Type*} [AddCommGroup A] [Fintype ι]
variable {P : A →+ A →+ ℝ} {f : A → ℝ}

/-- The quadratic expression associated with a finite list of marks. -/
noncomputable def gram (P : A →+ A →+ ℝ) (x : ι → A) (r : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, r i * (r j * P (x i) (x j))

theorem gram_int (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (x : ι → A) (n : ι → ℤ) :
    gram P x (fun i => (n i : ℝ)) = f (∑ i, n i • x i) := by
  unfold gram
  rw [← hd, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, hs, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_zsmul, zsmul_eq_mul]

theorem gram_scale (P : A →+ A →+ ℝ) (x : ι → A) (c : ℝ) (r : ι → ℝ) :
    gram P x (fun i => c * r i) = c ^ 2 * gram P x r := by
  unfold gram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem common_denominator (r : ι → ℚ) :
    ∃ d : ℝ, 0 < d ∧ ∃ n : ι → ℤ, ∀ i, d * (r i : ℝ) = (n i : ℝ) := by
  let D := ∏ i, (r i).den
  have hp : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (r i).den_nz)
  have hdiv (i : ι) : ∃ k : ℕ, D = (r i).den * k :=
    Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  choose k heq using hdiv
  refine ⟨D, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp),
    fun i => (k i : ℤ) * (r i).num, fun i => ?_⟩
  rw [heq i, Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
    mul_comm ((r i).den : ℝ) _, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (r i).den_nz)]

theorem gram_rat_nonneg (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hf : ∀ x, 0 ≤ f x) (x : ι → A) (r : ι → ℚ) :
    0 ≤ gram P x (fun i => (r i : ℝ)) := by
  obtain ⟨d, hp, n, heq⟩ := common_denominator r
  apply (mul_nonneg_iff_of_pos_left (pow_pos hp 2)).mp
  rw [← gram_scale, funext heq, gram_int hs hd]
  exact hf _

theorem continuous_gram (P : A →+ A →+ ℝ) (x : ι → A) : Continuous (gram P x) := by
  unfold gram
  refine continuous_finset_sum _ (fun i _ => ?_)
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact (continuous_apply i).mul ((continuous_apply j).mul continuous_const)

theorem gram_nonneg (hs : ∀ x y, P x y = P y x) (hd : ∀ x, P x x = f x)
    (hf : ∀ x, 0 ≤ f x) (x : ι → A) (r : ι → ℝ) : 0 ≤ gram P x r := by
  have dense : DenseRange (fun c : ι → ℚ => fun i => (c i : ℝ)) :=
    DenseRange.piMap (f := fun _ : ι => fun t : ℚ => (t : ℝ)) (fun _ => Rat.denseRange_cast)
  exact dense.induction_on (p := fun c => 0 ≤ gram P x c) r
    (isClosed_le continuous_const (continuous_gram P x)) (gram_rat_nonneg hs hd hf x)

theorem gram_of_counts (hq : QuadraticCount f) (hf : ∀ x, 0 ≤ f x)
    (x : ι → A) (r : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, r i * (r j * polar f (x i) (x j)) := by
  obtain ⟨Q, hs, hd⟩ := hq
  have hpolar (a b : A) : polar f a b = Q a b := by
    unfold polar
    simp only [← hd, map_add, AddMonoidHom.add_apply]
    rw [hs b a]
    ring
  simp_rw [hpolar]
  exact gram_nonneg hs hd hf x r

end R2D204.Quadratic
