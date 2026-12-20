import R2DPartI.CoinBoundary
import R2DPartI.Realization

/-!
# Two neighboring classes and the realization assumption in Postulate 3

Write i for the initial count of heads and k for the initial count of
tails. The two factors compare two different changes out of the common
class (i,k). A trip back over a single edge of the same native landscape
has reciprocal factors. The two comparisons answer different questions.

A candidate enclosure counts a high-leg occurrence by an ordered pair
of central realizations and a low-leg occurrence by an ordered pair of
opposed neighboring realizations. The count domain may give each pair
a common positive number of copies. This is a sufficient structural
assumption on the two occurrence records. Neither closure nor the native
binary counts imply this assignment.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.BinaryLegs
open Coins Realization

/-- Witnesses of the class with t tails among n binary positions. -/
abbrev Cell (n t : ℕ) := {x : Micro n // x.card = t}

theorem cell_count (n t : ℕ) : Fintype.card (Cell n t) = W n t := by
  simp only [Cell, W, Fintype.subtype_card]
  congr 1
  ext x
  rw [Finset.mem_powersetCard_univ, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

variable {i k : ℕ}

/-- Change one head to a tail in the central count. -/
theorem more_tails (hi : 0 < i) (k : ℕ) :
    (W (i+k) (k+1) : ℝ) / W (i+k) k = factor i k := by
  have pos := (W_pos (i+k) k).mpr (by omega)
  have h := native_ratio (i+k) k
  rw [Nat.add_sub_cancel] at h
  have r := CoinBoundary.ratio_of_cross pos (Nat.succ_pos k) h
  simpa only [factor, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using r

/-- Change one tail to a head in the same central count. -/
theorem fewer_tails (i : ℕ) (hk : 0 < k) :
    (W (i+k) (k-1) : ℝ) / W (i+k) k = factor k i := by
  have pos := (W_pos (i+k) k).mpr (by omega)
  have h := native_ratio (i+k) (k-1)
  rw [show k-1+1 = k by omega, show i+k-(k-1) = i+1 by omega] at h
  have r := CoinBoundary.ratio_of_cross pos (Nat.succ_pos i) h.symm
  simpa only [factor, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using r

/-- The return from (i−1,k+1) to (i,k) has numerator k+1.
The other outgoing factor from the common center has numerator k. -/
theorem same_edge (hi : 0 < i) (k : ℕ) :
    factor i k * factor (k+1) (i-1) = 1 := by
  have h := fewer_tails (i-1) (show 0 < k+1 by omega)
  rw [show i-1+(k+1) = i+k by omega, Nat.add_sub_cancel] at h
  have p : (0 : ℝ) < W (i+k) k := Nat.cast_pos.mpr ((W_pos _ _).mpr (by omega))
  have q : (0 : ℝ) < W (i+k) (k+1) := Nat.cast_pos.mpr ((W_pos _ _).mpr (by omega))
  rw [← more_tails hi k, ← h, div_mul_div_cancel₀ p.ne', div_self q.ne']

theorem same_edge_fails (hi : 0 < i) (hk : 0 < k) :
    ¬ FiniteEfficiency (factor i k * factor (k+1) (i-1)) i k := by
  rw [same_edge hi, FiniteEfficiency]
  exact (factor_bounds hi hk).2.ne'

/-- Two central realizations, with the order of the two roles fixed. -/
abbrev Central (i k : ℕ) := Cell (i+k) k × Cell (i+k) k

/-- Two opposed neighboring realizations in those roles. The number
of tails in the pair together is 2k, as in the central pair. -/
abbrev Opposed (i k : ℕ) := Cell (i+k) (k+1) × Cell (i+k) (k-1)

theorem central_pos (i k : ℕ) : 0 < Fintype.card (Central i k) := by
  have h := (W_pos (i+k) k).mpr (by omega)
  rw [Fintype.card_prod, cell_count]
  exact Nat.mul_pos h h

theorem opposed_pos (hi : 0 < i) (hk : 0 < k) :
    0 < Fintype.card (Opposed i k) := by
  rw [Fintype.card_prod, cell_count, cell_count]
  exact Nat.mul_pos ((W_pos _ _).mpr (by omega)) ((W_pos _ _).mpr (by omega))

/-- This is an identity of possible counts. It does not say which
possible pairs occur, or how many occurrences a pair represents. -/
theorem pair_ratio (hi : 0 < i) (hk : 0 < k) :
    (Fintype.card (Opposed i k) : ℝ) / Fintype.card (Central i k) =
    factor i k * factor k i := by
  simp only [Opposed, Central, Fintype.card_prod, cell_count, Nat.cast_mul]
  rw [← more_tails hi k, ← fewer_tails i hk, div_mul_div_comm]

/-- In the fixed-total two-peer model the second peer supplies the
remaining tails. The two cases are actual slices of the same enclosing
landscape, with their original multiplicities. -/
theorem enclosing_counts (i : ℕ) (hk : 0 < k) :
    slice (i+k) 1 (2*k) k = Fintype.card (Central i k) ∧
    slice (i+k) 1 (2*k) (k+1) = Fintype.card (Opposed i k) := by
  simp only [slice, extension_eq_choose, if_pos (show k ≤ 2*k by omega),
    if_pos (show k+1 ≤ 2*k by omega), mul_one, show 2*k-k = k by omega,
    show 2*k-(k+1) = k-1 by omega, Central, Opposed, Fintype.card_prod,
    cell_count, W_eq_choose, Nat.add_sub_cancel, and_self]

theorem enclosing_ratio (hi : 0 < i) (hk : 0 < k) :
    (slice (i+k) 1 (2*k) (k+1) : ℝ) / slice (i+k) 1 (2*k) k =
      factor i k * factor k i := by
  rw [(enclosing_counts i hk).1, (enclosing_counts i hk).2]
  exact pair_ratio hi hk

/-- Test other enclosing totals in the same two-peer model. On positive
support, requiring the same P3 factor product uniquely fixes the total.
No uniqueness over other possible enclosure architectures is claimed. -/
theorem total_iff (hi : 0 < i) (hk : 0 < k) (J : ℕ)
    (hc : 0 < slice (i+k) 1 J k) (ho : 0 < slice (i+k) 1 J (k+1)) :
    (slice (i+k) 1 J (k+1) : ℝ) / slice (i+k) 1 J k =
      factor i k * factor k i ↔ J = 2*k := by
  constructor
  · intro eq
    have lo := ((slice_pos _ _ _ _).mp ho).2.1
    have up := ((slice_pos _ _ _ _).mp hc).2.2
    rw [mul_one] at up
    let d := i+k-(J-(k+1))
    have hd : 0 < d := by unfold d; omega
    have h := slice_ratio (i+k) 1 J k lo
    rw [mul_one, Nat.add_sub_cancel] at h
    have ratio := CoinBoundary.ratio_of_cross hc (Nat.mul_pos (Nat.succ_pos k) hd) h
    have eq' := ratio.symm.trans eq
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, ← div_mul_div_comm] at eq'
    have pos : 0 < factor i k := by unfold factor; positivity
    have r : ((J-k : ℕ) : ℝ) / d = factor k i :=
      mul_left_cancel₀ pos.ne' eq'
    have pd : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have pi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have nat : (J-k)*(i+1) = k*d := by
      exact_mod_cast (div_eq_div_iff pd.ne' pi.ne').mp r
    have sum : d + (J-k) = i+k+1 := by unfold d; omega
    have final : (J-k)*(i+k+1) = k*(i+k+1) := by
      calc
        (J-k)*(i+k+1) = (J-k)*(i+1)+k*(J-k) := by ring
        _ = k*(d + (J-k)) := by rw [nat, Nat.left_distrib]
        _ = k*(i+k+1) := by rw [sum]
    have z := Nat.eq_of_mul_eq_mul_right (by omega : 0 < i+k+1) final
    omega
  · rintro rfl
    exact enclosing_ratio hi hk

/-- Interpret H and L as occurrences classified by the two adjacent
enclosing slices. The P1 log tolerance then passes unchanged to P3. -/
theorem error_equivalence (hi : 0 < i) (hk : 0 < k) (H L : ℕ) (ε : ℝ) :
    Proportional (Real.log ((L : ℝ) / H))
      (Real.log ((slice (i+k) 1 (2*k) (k+1) : ℝ) / slice (i+k) 1 (2*k) k)) ε ↔
    |Real.log ((L : ℝ) / H) - Real.log (factor i k * factor k i)| ≤ ε := by
  rw [enclosing_ratio hi hk, Proportional]

/-- In this comparison, exact P1 suffices for P3. The premise is about
counts in the enclosing classification, with H assigned to the central
class and L to its positive neighbor. -/
theorem from_enclosing_P1 (hi : 0 < i) (hk : 0 < k) {H L : ℕ}
    (hH : 0 < H) (hL : 0 < L)
    (p : Proportional (Real.log ((L : ℝ) / H))
      (Real.log ((slice (i+k) 1 (2*k) (k+1) : ℝ) / slice (i+k) 1 (2*k) k)) 0) :
    FiniteEfficiency ((L : ℝ) / H) i k := by
  have eq := abs_nonpos_iff.mp ((error_equivalence hi hk H L 0).mp p)
  have pos : (0 : ℝ) < (L : ℝ) / H := div_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr hH)
  exact Real.log_injOn_pos pos
    (factor_bounds hi hk).1 (sub_eq_zero.mp eq)

variable {H L : Type} [Fintype H] [Fintype L]

/-- P3 follows if the two actual occurrence domains consist of these
two classes of pairs with a common copy set. The bijections are inputs
to be constructed for a specific enclosure. -/
theorem from_pairs (hi : 0 < i) (hk : 0 < k)
    {Q : Type} [Fintype Q] [Nonempty Q]
    (high : H ≃ Central i k × Q) (low : L ≃ Opposed i k × Q) :
    FiniteEfficiency ((Fintype.card L : ℝ) / Fintype.card H) i k := by
  have hq : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [FiniteEfficiency, Fintype.card_congr high, Fintype.card_congr low,
    Fintype.card_prod, Fintype.card_prod (α := Central i k) (β := Q),
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hq.ne']
  exact pair_ratio hi hk

/-- One mark on each leg per completed cycle cannot yield P3. -/
theorem matched_fails [Nonempty H] (hi : 0 < i) (hk : 0 < k) (pair : H ≃ L) :
    ¬ FiniteEfficiency ((Fintype.card L : ℝ) / Fintype.card H) i k := by
  have h : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  rw [FiniteEfficiency, ← Fintype.card_congr pair, div_self h.ne']
  exact (factor_bounds hi hk).2.ne'

/-- The 5,5 control. The same edge has product one. The pair domain
has 44,100 opposed realizations and 63,504 central realizations. -/
theorem five_each :
    Fintype.card (Central 5 5) = 63504 ∧ Fintype.card (Opposed 5 5) = 44100 ∧
    (Fintype.card (Opposed 5 5) : ℝ) / Fintype.card (Central 5 5) = 25 / 36 ∧
    factor 5 5 * factor 6 4 = 1 := by
  refine ⟨?_, ?_, ?_, same_edge (by decide : 0 < 5) 5⟩
  · simp only [Central, Fintype.card_prod, cell_count, W_eq_choose]
    decide
  · simp only [Opposed, Fintype.card_prod, cell_count, W_eq_choose]
    decide
  · rw [pair_ratio (by decide) (by decide)]
    norm_num [factor]

end R2D.PartI.BinaryLegs
