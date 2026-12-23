import R2D189.Support
import R2D189.Average
import R2D189.Label

/-!
# Entropy cost of coupling to a common label

The two support estimates apply on opposite sides of the coupling.
Averaging their logarithms produces the same bound in both directions.
-/

noncomputable section
open scoped Classical
open Finset
namespace R2D189
open Average

variable {Ω α : Type} [Fintype Ω] [Nonempty Ω]

theorem support_log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x / y + 2) ≤ Real.log 3 + |Real.log x - Real.log y| := by
  have h := div_pos hx hy
  rw [← Real.log_div hx.ne' hy.ne']
  rcases le_total (x / y) 1 with hsmall | hbig
  · apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
    exact Real.log_le_log (by linarith) (by linarith)
  · refine le_trans ?_ (add_le_add_left (le_abs_self _) (Real.log 3))
    rw [← Real.log_mul (by norm_num) h.ne']
    exact Real.log_le_log (by linarith) (by linarith)

theorem support_ratio {n x y : ℕ} (hy : 0 < y) (h : n * y ≤ x + 2 * y) :
    (n : ℝ) ≤ (x : ℝ) / y + 2 := by
  have py : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  rw [div_add' _ _ _ py.ne', le_div_iff₀ py]
  exact_mod_cast h

omit [Nonempty Ω] in
theorem avg_over_label (g : Ω → ℝ) (M : ℕ) [NeZero M] :
    avg (fun z : Ω × Fin M => g z.1) = avg g := by
  have pos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold avg
  rw [Fintype.sum_prod_type]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Fintype.card_prod,
    Nat.cast_mul, ← mul_sum]
  rw [mul_comm (M : ℝ), mul_div_mul_right _ _ pos]

theorem label_cost_forward (X : Ω → α) (M : ℕ) (hM : 0 < M) :
    entropy (fun z : Ω × Fin M => (z.1, (X z.1, label X M z))) -
      entropy (fun z : Ω × Fin M => z.1) ≤
      Real.log 3 + avg (fun a => |Real.log (size X a) - Real.log M|) := by
  letI : NeZero M := ⟨hM.ne'⟩
  refine le_trans (support_bound (fun z : Ω × Fin M => z.1)
    (fun z => (X z.1, label X M z))
    (fun z => (M : ℝ) / size X z.1 + 2)
    (fun a b h => congrArg (fun u => (M : ℝ) / size X u + 2) h)
    (fun z => by convert support_ratio (size_pos X z.1) (label_forward X M z) using 1; congr!)) ?_
  rw [avg_over_label (fun a => Real.log ((M : ℝ) / size X a + 2)) M,
    ← avg_const (Ω := Ω) (Real.log 3), ← avg_add]
  apply avg_mono
  intro a
  rw [abs_sub_comm]
  exact support_log_ratio (Nat.cast_pos.mpr (NeZero.pos _)) (Nat.cast_pos.mpr (size_pos X a))

theorem label_cost_backward (X : Ω → α) (M : ℕ) (hM : 0 < M) :
    entropy (fun z : Ω × Fin M => ((X z.1, label X M z), z.1)) -
      entropy (fun z : Ω × Fin M => (X z.1, label X M z)) ≤
      Real.log 3 + avg (fun a => |Real.log (size X a) - Real.log M|) := by
  letI : NeZero M := ⟨hM.ne'⟩
  refine le_trans (support_bound (fun z : Ω × Fin M => (X z.1, label X M z))
    (fun z => z.1)
    (fun z => (size X z.1 : ℝ) / M + 2)
    (fun a b h => by simp only [size_filter, (Prod.mk.inj h).1])
    (fun z => by convert support_ratio (NeZero.pos _) (label_backward X M z) using 1; congr!)) ?_
  rw [avg_over_label (fun a => Real.log ((size X a : ℝ) / M + 2)) M,
    ← avg_const (Ω := Ω) (Real.log 3), ← avg_add]
  apply avg_mono
  intro a
  exact support_log_ratio (Nat.cast_pos.mpr (size_pos X a)) (Nat.cast_pos.mpr (NeZero.pos _))

end R2D189
