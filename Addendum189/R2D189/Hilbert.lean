import R2D189.Vectors
import R2D189.Independent
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# What the Hilbert representation does and does not preserve

The points separate partitions at every finite exponent. At p = 2 we can compare
the actual Hilbert inner product for independent bits with the orthogonality rule.
-/

noncomputable section
namespace R2D189.Probes

open scoped ENNReal RealInnerProductSpace
open Finset

variable {Ω A B : Type} [Fintype Ω]

/-- No two distinct partitions of the original domain acquire the same point. -/
theorem point_eq_iff (X : Ω → A) (Y : Ω → B) (p : ℝ≥0∞) (hp : 1 ≤ p.toReal) :
    point X p hp = point Y p hp ↔ ∀ a b, X b = X a ↔ Y b = Y a := by
  constructor
  · intro e
    apply (pair_tests_iff X Y).mp
    intro a b
    haveI : Nonempty Ω := ⟨a⟩
    have hn : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    have hpos : 0 < weight Ω 0 := by unfold weight; positivity
    apply mul_right_cancel₀ (Real.rpow_pos_of_pos hpos p.toReal⁻¹).ne'
    exact congrArg (fun z : lp (fun _ : Coord Ω => ℝ) p =>
      z ⟨0,a,fun _ : Fin 1 => b⟩) e
  · intro h
    apply lp.ext
    funext i
    change scaled p.toReal (raw X) i = scaled p.toReal (raw Y) i
    unfold scaled raw
    rw [probe_eq, probe_eq]
    have ev : (∀ j, X (i.2.2 j) ≠ X i.2.1) ↔ (∀ j, Y (i.2.2 j) ≠ Y i.2.1) :=
      forall_congr' (fun j => not_congr (h _ _))
    by_cases hx : ∀ j, X (i.2.2 j) ≠ X i.2.1
    · rw [if_pos hx, if_pos (ev.mp hx)]
    · rw [if_neg hx, if_neg (mt ev.mpr hx)]

/-- With exponent one the count difference is the distance itself. -/
theorem linear_gap [Nonempty Ω] {X : Ω → A} {Y : Ω → B} (h : Refines X Y) :
    dist (point X 1 (by norm_num)) (point Y 1 (by norm_num)) =
      R2D189.entropy X - R2D189.entropy Y := by
  rw [dist_eq_norm]
  simpa using point_gap h 1 (by norm_num)

theorem inner_coordinate (X : Ω → A) (Y : Ω → B) (i : Coord Ω) :
    ⟪point X 2 (by norm_num) i, point Y 2 (by norm_num) i⟫ =
      raw X i * raw Y i * weight Ω i.1 := by
  rw [real_inner_comm, RCLike.inner_apply]
  simp only [conj_trivial]
  change scaled (2 : ℝ≥0∞).toReal (raw X) i * scaled (2 : ℝ≥0∞).toReal (raw Y) i = _
  simp only [scaled, ENNReal.toReal_ofNat]
  rw [mul_mul_mul_comm, ← sq, ← Real.rpow_two,
    Real.rpow_inv_rpow (weight_nonneg Ω i.1) (by norm_num)]

theorem inner_levels (X : Ω → A) (Y : Ω → B) :
    ⟪point X 2 (by norm_num), point Y 2 (by norm_num)⟫ = ∑' n, pairLevel X Y n := by
  rw [lp.inner_eq_tsum, (lp.summable_inner (𝕜 := ℝ) _ _).tsum_sigma]
  apply tsum_congr
  intro n
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [inner_coordinate, raw, pairLevel, weight, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

/-- Two fair independent bits have strictly positive inner product under this embedding. -/
theorem hilbert_bits :
    ⟪point (Ω := Bool × Bool) Prod.fst 2 (by norm_num),
      point (Ω := Bool × Bool) Prod.snd 2 (by norm_num)⟫ = Real.log (4 / 3) := by
  rw [inner_levels, bit_pair_sum.tsum_eq]

end R2D189.Probes
