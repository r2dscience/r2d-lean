import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fintype.Powerset

/-!
# Part I, Appendix B • The recursive coin construction

A set lists the positions showing tails. Size gives the readable classification.
A second boundary takes landscapes as inputs. Its primary count is a recursive
sum of compatible products. The closed form follows by Vandermonde's identity.
All ratios below are exact identities of natural numbers after cross multiplication.
-/

set_option autoImplicit false

namespace R2D.PartI.Coins
open Finset

/-! ## B.1–B.5. One landscape -/

abbrev Micro (n : ℕ) := Finset (Fin n)

/-- A formal realization is read only through its number of tails. -/
def classify {n : ℕ} (x : Micro n) : Fin (n + 1) := ⟨x.card, Nat.lt_succ_of_le (card_finset_fin_le x)⟩

/-- Every one of the n + 1 readable classes occurs. -/
theorem classify_onto (n : ℕ) : Function.Surjective (@classify n) := by
  intro i
  have h : (powersetCard i.val (univ : Finset (Fin n))).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_fin]; exact Nat.le_of_lt_succ i.isLt)
  obtain ⟨x, hx⟩ := h
  exact ⟨x, Fin.ext (mem_powersetCard_univ.mp hx)⟩

/-- W is defined by a fiber cardinality, with zero outside the readable range. -/
def W (n i : ℕ) : ℕ := (powersetCard i (univ : Finset (Fin n))).card

theorem W_fiber (n : ℕ) (i : Fin (n + 1)) :
    W n i.val = Fintype.card {x : Micro n // classify x = i} := by
  simp only [W, Fintype.subtype_card]
  congr 1
  ext x
  rw [mem_powersetCard_univ, mem_filter, and_iff_right (mem_univ x)]
  rw [Fin.ext_iff]
  rfl

theorem W_eq_choose (n i : ℕ) : W n i = n.choose i := by
  rw [W, card_powersetCard, card_fin]

theorem W_pos (n i : ℕ) : 0 < W n i ↔ i ≤ n := by
  rw [W_eq_choose, Nat.pos_iff_ne_zero, Ne, Nat.choose_eq_zero_iff, not_lt]

theorem native_total (n : ℕ) :
    (∑ i ∈ range (n + 1), W n i) = Fintype.card (Micro n) := by
  simp only [W_eq_choose, Nat.sum_range_choose, Micro, Fintype.card_finset, Fintype.card_fin]

theorem ten_coins :
    Fintype.card (Fin (10 + 1)) = 11 ∧ Fintype.card (Micro 10) = 1024 ∧
    W 10 0 = 1 ∧ W 10 5 = 252 ∧ W 10 6 = 210 := by
  simp only [Micro, Fintype.card_finset, Fintype.card_fin, W_eq_choose]
  decide

/-- Inserting a new tail is a one-step change of the readable count. -/
theorem change_peer {n : ℕ} {x : Micro n} {a : Fin n} (ha : a ∉ x) :
    (classify (insert a x)).val = (classify x).val + 1 :=
  card_insert_of_not_mem ha

/-- Distinct eligible peers give different realizations with the same reading. -/
theorem source_unresolved {n : ℕ} {x : Micro n} {a b : Fin n}
    (ha : a ∉ x) (hb : b ∉ x) (hab : a ≠ b) :
    insert a x ≠ insert b x ∧ classify (insert a x) = classify (insert b x) := by
  constructor
  · intro h
    have hmem : a ∈ insert b x := h ▸ mem_insert_self a x
    exact ha ((mem_insert.mp hmem).resolve_left hab)
  · exact Fin.ext ((change_peer ha).trans (change_peer hb).symm)

theorem native_ratio (n i : ℕ) :
    W n (i + 1) * (i + 1) = W n i * (n - i) := by
  rw [W_eq_choose, W_eq_choose, Nat.choose_succ_right_eq]

/-! ## B.6–B.9. Replacing landscapes -/

/-- With no peers only total zero is possible, in one way. For a new peer,
each allowed split of the total contributes one product of multiplicities. -/
def compose (n : ℕ) : ℕ → ℕ → ℕ
  | 0, J => if J = 0 then 1 else 0
  | r + 1, J => ∑ p ∈ antidiagonal J, W n p.1 * compose n r p.2

theorem compose_eq_choose (n r J : ℕ) : compose n r J = (n * r).choose J := by
  induction r generalizing J with
  | zero => cases J <;> simp [compose]
  | succ r ih =>
    rw [compose, Nat.mul_succ, Nat.add_comm (n * r), Nat.add_choose_eq]
    exact sum_congr rfl fun p _ => by rw [W_eq_choose, ih]

theorem composed_total (n r : ℕ) :
    (∑ J ∈ range (n * r + 1), compose n r J) = (2 ^ n) ^ r := by
  simp only [compose_eq_choose, Nat.sum_range_choose, pow_mul]

theorem ten_landscapes (J : ℕ) : compose 10 10 J = Nat.choose 100 J :=
  compose_eq_choose 10 10 J

/-- r counts the *other* peers. If i exceeds J, no extension exists.
This guard prevents truncated natural subtraction from creating a spurious match. -/
def extension (n r J i : ℕ) : ℕ := if i ≤ J then compose n r (J - i) else 0

def slice (n r J i : ℕ) : ℕ := W n i * extension n r J i

theorem extension_eq_choose (n r J i : ℕ) :
    extension n r J i = if i ≤ J then (n * r).choose (J - i) else 0 := by
  simp only [extension, compose_eq_choose]

theorem extension_pos (n r J i : ℕ) :
    0 < extension n r J i ↔ i ≤ J ∧ J - i ≤ n * r := by
  rw [extension_eq_choose]
  split
  · rename_i hi
    rw [Nat.pos_iff_ne_zero, Ne, Nat.choose_eq_zero_iff, not_lt, and_iff_right hi]
  · rename_i hi
    simp [hi]

theorem slice_pos (n r J i : ℕ) :
    0 < slice n r J i ↔ i ≤ n ∧ i ≤ J ∧ J - i ≤ n * r := by
  rw [slice, ← W_pos n i, ← extension_pos n r J i]
  simp only [Nat.pos_iff_ne_zero, ne_eq, mul_eq_zero, not_or]

/-- Without fixing an enclosing total, each admissible local possibility
admits every joint realization of the other r peers. -/
theorem uniform_extensions (n r i : ℕ) :
    (∑ j ∈ range (n * r + 1), extension n r (i + j) i) = (2 ^ n) ^ r := by
  rw [← composed_total]
  apply sum_congr rfl
  intro j _
  simp [extension]

/-! ## B.10–B.14. Enclosing direction, reconstruction and closure -/

/-- This form does not divide. For the directional ratio both adjacent
extension counts must also be positive. -/
theorem extension_ratio (n r J i : ℕ) (hi : i < J) :
    extension n r J (i + 1) * (n * r - (J - (i + 1))) =
      extension n r J i * (J - i) := by
  rw [extension_eq_choose, extension_eq_choose, if_pos (show i + 1 ≤ J from hi), if_pos hi.le]
  rw [show J - i = J - (i + 1) + 1 by omega, Nat.choose_succ_right_eq]

/-- Summing over the selected peer's actual readable range 0 through n
reconstructs the enclosing count, also when J lies outside its range. -/
theorem reconstruction (n r J : ℕ) :
    (∑ i ∈ range (n + 1), slice n r J i) = compose n (r + 1) J := by
  have hj : (∑ i ∈ range (J + 1), slice n r J i) = compose n (r + 1) J := by
    rw [compose, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_congr rfl fun i hi => by
      rw [slice, extension, if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [← hj]
  rcases le_total n J with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    rw [mem_range] at hi
    rw [slice, W_eq_choose, Nat.choose_eq_zero_of_lt (by omega : n < i), zero_mul]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    rw [mem_range] at hi
    rw [slice, extension, if_neg (by omega : ¬ i ≤ J), mul_zero]

/-- Exact adjacent ratio of the full enclosing-compatible counts. -/
theorem slice_ratio (n r J i : ℕ) (hi : i < J) :
    slice n r J (i + 1) * ((i + 1) * (n * r - (J - (i + 1)))) =
      slice n r J i * ((n - i) * (J - i)) := by
  unfold slice
  rw [mul_mul_mul_comm, native_ratio, extension_ratio n r J i hi, mul_mul_mul_comm]

/-- For any number and size of peers, the sign test is a comparison of
small integers. No logarithm or division is involved. -/
theorem slice_rises_iff (n r J i : ℕ) (hi : i < J) (hn : i ≤ n) (hj : J - i ≤ n * r) :
    slice n r J i < slice n r J (i + 1) ↔
    (i + 1) * (n * r - (J - (i + 1))) < (n - i) * (J - i) := by
  have hd : 0 < (i + 1) * (n * r - (J - (i + 1))) :=
    Nat.mul_pos (by omega) (by omega)
  have hp := (slice_pos n r J i).mpr ⟨hn, hi.le, hj⟩
  rw [← Nat.mul_lt_mul_right hd, slice_ratio n r J i hi, Nat.mul_lt_mul_left hp]

-- Transport only the small arithmetic factors. This keeps the large
-- recursive sums symbolic throughout each concrete proof.
private theorem specialize_ratio (f : ℕ → ℕ) (i p q : ℕ)
    (h : f (i + 1) * p = f i * q) (j a b : ℕ) (hj : i + 1 = j) (ha : p = a) (hb : q = b) :
    f j * a = f i * b := by rw [← hj, ← ha, ← hb, h]

private theorem ten_extension (J a b : ℕ) (hi : 5 < J)
    (ha : 90 - (J - 6) = a) (hb : J - 5 = b) :
    extension 10 9 J 6 * a = extension 10 9 J 5 * b :=
  specialize_ratio (extension 10 9 J) 5 (10 * 9 - (J - (5 + 1))) (J - 5)
    (extension_ratio 10 9 J 5 hi) 6 a b rfl ha hb

/-- B.11. Cross products preserve the exact fractions without rounding. -/
theorem native_five_six : W 10 6 * 6 = W 10 5 * 5 := by
  simpa only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] using native_ratio 10 5

theorem forward_extension : extension 10 9 60 6 * 36 = extension 10 9 60 5 * 55 := by
  exact ten_extension 60 36 55 (by decide) rfl rfl

theorem forward_slice : slice 10 9 60 6 * 216 = slice 10 9 60 5 * 275 := by
  exact specialize_ratio (slice 10 9 60) 5 ((5 + 1) * (10 * 9 - (60 - (5 + 1))))
    ((10 - 5) * (60 - 5)) (slice_ratio 10 9 60 5 (by decide)) 6 216 275 rfl rfl rfl

theorem reversal :
    W 10 6 < W 10 5 ∧ slice 10 9 60 5 < slice 10 9 60 6 := by
  constructor
  · rw [W_eq_choose, W_eq_choose]
    decide
  · exact (slice_rises_iff 10 9 60 5 (by decide) (by decide) (by decide)).mpr (by decide)

/-- B.12. All eleven local readings recover the count of a fixed whole. -/
theorem ten_reconstruction (J : ℕ) :
    (∑ i ∈ range 11, slice 10 9 J i) = Nat.choose 100 J :=
  (reconstruction 10 9 J).trans (ten_landscapes J)

/-- B.13. The return 6 → 5 takes place under a different enclosing total. -/
theorem return_extension : extension 10 9 40 5 * 35 = extension 10 9 40 6 * 56 := by
  exact (ten_extension 40 56 35 (by decide) rfl rfl).symm

private theorem combine_legs (a b c d : ℕ) (h : a * 36 = b * 55) (l : c * 35 = d * 56) :
    (a * c) * 63 = (b * d) * 154 := by
  have hprod : a * c * (36 * 35) = b * d * (55 * 56) := by
    rw [mul_mul_mul_comm, h, l, mul_mul_mul_comm]
  omega

/-- The product of extension ratios on the round trip is 154 / 63. -/
theorem changed_closure :
    (extension 10 9 60 6 * extension 10 9 40 5) * 63 =
    (extension 10 9 60 5 * extension 10 9 40 6) * 154 := by
  exact combine_legs _ _ _ _ forward_extension return_extension

theorem closure_positive :
    extension 10 9 60 5 * extension 10 9 40 6 <
      extension 10 9 60 6 * extension 10 9 40 5 := by
  have hpos := Nat.mul_pos ((extension_pos 10 9 60 5).mpr (by decide))
    ((extension_pos 10 9 40 6).mpr (by decide))
  have increase (a b : ℕ) (hb : 0 < b) (h : a * 63 = b * 154) : b < a := by omega
  exact increase _ _ hpos changed_closure

/-- B.14. The same 5 → 6 local comparison under three enclosing totals. -/
theorem open_path :
    extension 10 9 60 6 * 36 = extension 10 9 60 5 * 55 ∧
    extension 10 9 61 6 * 35 = extension 10 9 61 5 * 56 ∧
    extension 10 9 62 6 * 34 = extension 10 9 62 5 * 57 :=
  ⟨forward_extension, ten_extension 61 35 56 (by decide) rfl rfl,
    ten_extension 62 34 57 (by decide) rfl rfl⟩

/-! ## Consequences of B.10–B.11. Two distinct thresholds

Both adjacent fibers must be positive for the two logarithmic comparisons.
The extension ratio first exceeds one at 51 tails. It first offsets the
native disadvantage of six tails at 55.
-/

theorem overlap_five_six (J : ℕ) :
    0 < slice 10 9 J 5 ∧ 0 < slice 10 9 J 6 ↔ 6 ≤ J ∧ J ≤ 95 := by
  rw [slice_pos, slice_pos]
  omega

private theorem compare_ratio (x y p q : ℕ) (hx : 0 < x) (hp : 0 < p)
    (hscale : y * p = x * q) : (x < y ↔ p < q) ∧ (y < x ↔ q < p) := by
  constructor <;> rw [← Nat.mul_lt_mul_right hp, hscale, Nat.mul_lt_mul_left hx]

theorem extension_threshold (J : ℕ) (lo : 6 ≤ J) (hi : J ≤ 95) :
    (extension 10 9 J 5 < extension 10 9 J 6 ↔ 51 ≤ J) ∧
    (extension 10 9 J 6 < extension 10 9 J 5 ↔ J ≤ 50) := by
  have hx := (extension_pos 10 9 J 5).mpr (by omega)
  have hp : 0 < 90 - (J - 6) := by omega
  have h := compare_ratio _ _ _ _ hx hp (ten_extension J _ _ (by omega) rfl rfl)
  rw [h.1, h.2]
  omega

theorem slice_threshold (J : ℕ) (lo : 6 ≤ J) (hi : J ≤ 95) :
    (slice 10 9 J 5 < slice 10 9 J 6 ↔ 55 ≤ J) ∧
    (slice 10 9 J 6 < slice 10 9 J 5 ↔ J ≤ 54) := by
  have hx := ((overlap_five_six J).mpr ⟨lo, hi⟩).1
  have hp : 0 < 6 * (90 - (J - 6)) := by omega
  have hs := specialize_ratio (slice 10 9 J) 5 ((5 + 1) * (10 * 9 - (J - (5 + 1))))
    ((10 - 5) * (J - 5)) (slice_ratio 10 9 J 5 (by omega)) 6 (6 * (90 - (J - 6)))
    (5 * (J - 5)) rfl rfl rfl
  have h := compare_ratio _ _ _ _ hx hp hs
  rw [h.1, h.2]
  omega

/-- At 54, extension already favors six while the full count still favors five.
At 55, both favor six. -/
theorem crossover_54_55 :
    extension 10 9 54 5 < extension 10 9 54 6 ∧
    slice 10 9 54 6 < slice 10 9 54 5 ∧
    extension 10 9 55 5 < extension 10 9 55 6 ∧
    slice 10 9 55 5 < slice 10 9 55 6 :=
  ⟨(extension_threshold 54 (by decide) (by decide)).1.mpr (by decide),
   (slice_threshold 54 (by decide) (by decide)).2.mpr (by decide),
   (extension_threshold 55 (by decide) (by decide)).1.mpr (by decide),
   (slice_threshold 55 (by decide) (by decide)).1.mpr (by decide)⟩

end R2D.PartI.Coins
