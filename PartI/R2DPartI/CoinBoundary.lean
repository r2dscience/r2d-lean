import R2DPartI.Compatibility
import R2DPartI.Coins

/-!
# Connecting the abstract boundary to Appendix B

A distinguished peer is classified by its number of tails. For fixed J,
the remaining r landscapes are represented by as many witnesses as their
recursive composition permits. Their labels have no physical interpretation.
Only the enclosing classification is used to partition the whole.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open R2D.PartI.Coins

namespace R2D.PartI.CoinBoundary

def coins (n : ℕ) : Boundary (Micro n) (Fin (n + 1)) :=
  Boundary.unrestricted classify

/-- The abstract and concrete descriptions can decide class equality
differently. The cardinality is independent of that implementation. -/
theorem count_unique (T : Type) (a b : Fintype T) :
    @Fintype.card T a = @Fintype.card T b :=
  congrArg (@Fintype.card T) (Subsingleton.elim a b)

theorem native (n : ℕ) (i : Fin (n + 1)) : (coins n).W i = W n i.val := by
  rw [coins, Boundary.unrestricted_W, W_fiber]
  unfold fiberCount
  exact count_unique _ _ _

theorem native_card (n : ℕ) : (coins n).theta = 2 ^ n := by
  rw [Boundary.theta_all _ (fun _ => trivial), Fintype.card_finset, Fintype.card_fin]

abbrev ClassWitness (n r J : ℕ) (i : Fin (n + 1)) :=
  (coins n).Fiber i × Fin (extension n r J i.val)

abbrev Whole (n r J : ℕ) := (i : Fin (n + 1)) × ClassWitness n r J i

def compatible (n r J : ℕ) (i : Fin (n + 1)) (u : Whole n r J) : Prop :=
  u.fst = i

theorem partition (n r J : ℕ) : Compatibility.Partitions (compatible n r J) :=
  Compatibility.classified_partition Sigma.fst

/-- A conditional enclosing fiber is equivalent to a local fiber paired
with a compatible witness for the remaining peers. -/
def split (n r J : ℕ) (i : Fin (n + 1)) :
    {u : Whole n r J // compatible n r J i u} ≃ ClassWitness n r J i where
  toFun := fun ⟨⟨k, x⟩, h⟩ => (show k = i from h) ▸ x
  invFun x := ⟨⟨i, x⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨k, x⟩, h⟩
    change k = i at h
    subst k
    rfl
  right_inv _ := rfl

theorem conditional_slice (n r J : ℕ) (i : Fin (n + 1)) :
    Compatibility.conditional (compatible n r J) i = slice n r J i.val := by
  rw [Compatibility.conditional, Fintype.card_congr (split n r J i),
    Fintype.card_prod, Fintype.card_fin, slice, ← native]
  apply congrArg (fun x => x * extension n r J i.val)
  unfold Boundary.W fiberCount
  exact count_unique _ _ _

/-- Definition 19 specializes to the integer extension count in this family. -/
theorem extension_exact (n r J : ℕ) (i : Fin (n + 1)) :
    Compatibility.extension (compatible n r J) (coins n) i =
      (extension n r J i.val : ℝ) := by
  have h := (W_pos n i.val).mpr (Nat.le_of_lt_succ i.isLt)
  rw [Compatibility.extension, Readings.K, native, conditional_slice, slice,
    Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr h).ne']

theorem whole_card (n r J : ℕ) :
    Fintype.card (Whole n r J) = (n * (r + 1)).choose J := by
  rw [Compatibility.reconstruction _ (partition n r J)]
  simp_rw [conditional_slice]
  rw [Fin.sum_univ_eq_sum_range (fun i => slice n r J i),
    Coins.reconstruction, compose_eq_choose]

/-- Reconstruction by actual compatible classes, on their positive support.
This remains valid at J = 0 and at the opposite endpoint. -/
theorem reconstruct_from_possibility (n r J : ℕ) :
    ((n * (r + 1)).choose J : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < Compatibility.conditional (compatible n r J) i),
        ((coins n).W i : ℝ) *
        Real.exp (Compatibility.possibility (compatible n r J) (coins n) i) := by
  rw [← whole_card]
  apply Compatibility.reconstruction_support _ _ (partition n r J)
  intro i _
  rw [native, W_pos]
  exact Nat.le_of_lt_succ i.isLt

/-- Convert an exact count cross product without evaluating a large binomial. -/
theorem ratio_of_cross {x y p q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (h : y * q = x * p) : (y : ℝ) / x = (p : ℝ) / q := by
  apply (div_eq_div_iff (Nat.cast_pos.mpr hx).ne' (Nat.cast_pos.mpr hq).ne').mpr
  rw [mul_comm (p : ℝ)]
  exact_mod_cast h

/-- T7 applies to the actual counts even at enclosing totals other than 60. -/
theorem log_direction (n r J i k : ℕ)
    (hi : 0 < slice n r J i) (hk : 0 < slice n r J k) :
    (Real.log (W n k) - Real.log (W n i)) +
    Readings.deltaP (extension n r J i) (extension n r J k) =
    Real.log ((slice n r J k : ℝ) / slice n r J i) := by
  have hx (j : ℕ) (hj : 0 < slice n r J j) :
      (0 : ℝ) < W n j ∧ (0 : ℝ) < extension n r J j := by
    obtain ⟨h₁, h₂, h₃⟩ := (slice_pos n r J j).mp hj
    exact ⟨Nat.cast_pos.mpr ((W_pos n j).mpr h₁),
      Nat.cast_pos.mpr ((extension_pos n r J j).mpr ⟨h₂, h₃⟩)⟩
  obtain ⟨wi, ei⟩ := hx i hi
  obtain ⟨wk, ek⟩ := hx k hk
  rw [Real.log_div (Nat.cast_pos.mpr hk).ne' (Nat.cast_pos.mpr hi).ne',
    slice, slice, Nat.cast_mul, Nat.cast_mul, Real.log_mul wk.ne' ek.ne',
    Real.log_mul wi.ne' ei.ne', Readings.deltaP]
  ring

theorem at_sixty :
    (Real.log (W 10 6) - Real.log (W 10 5)) +
    Readings.deltaP (extension 10 9 60 5) (extension 10 9 60 6) =
    Real.log (275 / 216) := by
  have p := (overlap_five_six 60).mpr (by decide)
  rw [log_direction 10 9 60 5 6 p.1 p.2,
    ratio_of_cross p.1 (by decide : 0 < 216) forward_slice]
  norm_num

/-- Appendix B.13. Native entropy closes while the extension difference
accumulates to a strictly positive logarithm. -/
theorem at_sixty_then_forty :
    (Real.log (W 10 6) - Real.log (W 10 5)) +
      (Real.log (W 10 5) - Real.log (W 10 6)) = 0 ∧
    Readings.deltaP (extension 10 9 60 5) (extension 10 9 60 6) +
      Readings.deltaP (extension 10 9 40 6) (extension 10 9 40 5) =
      Real.log (154 / 63) ∧ 0 < Real.log (154 / 63) := by
  refine ⟨sub_add_sub_cancel _ _ _ |>.trans (sub_self _), ?_, Real.log_pos (by norm_num)⟩
  have a := (extension_pos 10 9 60 5).mpr (by decide)
  have b := (extension_pos 10 9 60 6).mpr (by decide)
  have c := (extension_pos 10 9 40 5).mpr (by decide)
  have d := (extension_pos 10 9 40 6).mpr (by decide)
  have ratio := ratio_of_cross (Nat.mul_pos a d) (by decide : 0 < 63) changed_closure
  rw [Readings.asymmetric_ratio (Nat.cast_pos.mpr a) (Nat.cast_pos.mpr b)
    (Nat.cast_pos.mpr c) (Nat.cast_pos.mpr d), ← Nat.cast_mul, ← Nat.cast_mul, ratio]
  norm_num

end R2D.PartI.CoinBoundary
