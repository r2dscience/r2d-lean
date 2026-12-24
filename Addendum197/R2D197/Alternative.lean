import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integer alternative for strict inequalities

Eliminate one coordinate at a time. A pair of opposite signs gives a new
row by *repetition* of both old rows, so a cancellation always lifts to a
cancellation. In the other direction, scale the remaining integer weights
to make room for a strict integer choice at the eliminated coordinate.
-/

namespace R2D197.Alternative

variable {ι κ : Type*}

/-- A single positive integer can offset all entries of a finite family. -/
private theorem offset [Fintype κ] (a : κ → ℤ) :
    ∃ m : ℤ, 0 < m ∧ ∀ i, 0 < a i + m := by
  refine ⟨(∑ i, |a i|) + 1, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  · intro i
    have h : |a i| ≤ ∑ j, |a j| :=
      Finset.single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_le_abs (a i)
    omega

/-- Minimize the ratio of the remaining score to the positive coefficient.
The comparison is restated over the integers by cross multiplication. -/
private theorem tightest [Fintype κ] (a c : κ → ℤ) (h : ∃ i, 0 < a i) :
    ∃ p, 0 < a p ∧ ∀ i, 0 < a i → c p * a i ≤ c i * a p := by
  let s := Finset.univ.filter fun i => 0 < a i
  obtain ⟨k, hk⟩ := h
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun i => (c i : ℚ) / a i) hs
  have hap := (Finset.mem_filter.mp hp).2
  refine ⟨p, hap, ?_⟩
  intro i hi
  have hr := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hr' := (div_le_div_iff₀ (by exact_mod_cast hap : (0 : ℚ) < a p)
    (by exact_mod_cast hi : (0 : ℚ) < a i)).mp hr
  exact_mod_cast hr'

/-- A choice of the missing weight and a common multiplier on all the others.
With a positive coefficient present, move one integer step beyond the
tightest lower bound after scaling. The mixed determinants are at least one. -/
private theorem interpolate [Fintype κ] (a c : κ → ℤ)
    (hz : ∀ i, a i = 0 → 0 < c i)
    (hmix : ∀ p n, 0 < a p → a n < 0 → 0 < -a n * c p + a p * c n) :
    ∃ x k : ℤ, ∀ i, 0 < a i * x + k * c i := by
  by_cases h : ∃ p, 0 < a p
  · obtain ⟨p, hp, hmin⟩ := tightest a c h
    obtain ⟨m, hm, hma⟩ := offset a
    refine ⟨-c p * m + 1, m * a p, ?_⟩
    intro i
    rw [show a i * (-c p * m + 1) + m * a p * c i =
          a i + m * (-a i * c p + a p * c i) by ring]
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hdet : 1 ≤ -a i * c p + a p * c i := hmix p i hp hi
      have hle := mul_le_mul_of_nonneg_left hdet hm.le
      rw [mul_one] at hle
      exact (hma i).trans_le (add_le_add_left hle _)
    · simp only [hi, neg_zero, zero_mul, zero_add]
      exact mul_pos hm (mul_pos hp (hz i hi))
    · have hdet : 0 ≤ -a i * c p + a p * c i := by linarith only [hmin i hi]
      exact add_pos_of_pos_of_nonneg hi (mul_nonneg hm.le hdet)
  · obtain ⟨m, hm, hmc⟩ := offset c
    refine ⟨-m, 1, ?_⟩
    intro i
    rw [one_mul]
    by_cases hi : a i = 0
    · simpa [hi] using hz i hi
    · have h' : ¬ 0 < a i := fun hp => h ⟨i, hp⟩
      have hle := mul_le_mul_of_nonneg_right (show 1 ≤ -a i by omega) hm.le
      rw [one_mul, neg_mul, ← mul_neg] at hle
      have := hmc i
      omega

/-- Keep the rows already zero in column `j` and all pairs of rows of
opposite signs there. Both pieces can be empty. -/
private abbrev Reduced (d : κ → ι → ℤ) (j : ι) :=
  {i // d i j = 0} ⊕ {p : κ × κ // 0 < d p.1 j ∧ d p.2 j < 0}

private def expand (d : κ → ι → ℤ) (j : ι) : Reduced d j → List κ
  | .inl i => [i.val]
  | .inr p =>
    List.replicate (-d p.val.2 j).toNat p.val.1 ++ List.replicate (d p.val.1 j).toNat p.val.2

private def row (d : κ → ι → ℤ) (j : ι) : Reduced d j → ι → ℤ
  | .inl i => d i.val
  | .inr p => fun k => -d p.val.2 j * d p.val.1 k + d p.val.1 j * d p.val.2 k

private theorem expand_nonempty (d : κ → ι → ℤ) (j : ι) (r : Reduced d j) :
    expand d j r ≠ [] := by
  rcases r with i | p
  · simp [expand]
  · have hp := p.property.1
    intro hempty
    simp only [expand, List.append_eq_nil_iff, List.replicate_eq_nil_iff] at hempty
    omega

private theorem row_zero (d : κ → ι → ℤ) (j : ι) (r : Reduced d j) :
    row d j r j = 0 := by
  rcases r with i | p
  · exact i.property
  · simp only [row]
    ring

private theorem expand_sum (d : κ → ι → ℤ) (j : ι) (r : Reduced d j) (k : ι) :
    ((expand d j r).map (fun i => d i k)).sum = row d j r k := by
  rcases r with i | p
  · simp [expand, row]
  · simp only [expand, row, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Int.toNat_of_nonneg p.property.1.le,
      Int.toNat_of_nonneg (neg_nonneg.mpr p.property.2.le)]

private theorem expand_all (d : κ → ι → ℤ) (j : ι) (l : List (Reduced d j)) (k : ι) :
    ((l.flatMap (expand d j)).map (fun i => d i k)).sum =
      (l.map (fun r => row d j r k)).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, expand_sum, ih]
    rfl

/-- Absence of cancellation survives projection because every expanded
row has zero in the column being removed. -/
private theorem reduce_no_cancel [DecidableEq ι] (d : κ → ι → ℤ) (j : ι) (s : Finset ι)
    (h : ¬ ∃ l : List κ, l ≠ [] ∧ ∀ k ∈ insert j s, (l.map (fun i => d i k)).sum = 0) :
    ¬ ∃ l : List (Reduced d j), l ≠ [] ∧ ∀ k ∈ s, (l.map (fun i => row d j i k)).sum = 0 := by
  rintro ⟨l, hl, hsum⟩
  apply h
  refine ⟨l.flatMap (expand d j), ?_, ?_⟩
  · intro hempty
    cases l with
    | nil => exact hl rfl
    | cons r l =>
      exact expand_nonempty d j r (List.flatMap_eq_nil_iff.mp hempty r (by simp))
  · intro k hk
    rw [expand_all]
    rcases Finset.mem_insert.mp hk with rfl | hks
    · simp [row_zero]
    · exact hsum k hks

/-- Lift strict feasibility of the smaller system by choosing the missing
weight and rescaling the other coordinates together. -/
private theorem lift_weights [DecidableEq ι] [Fintype κ] (d : κ → ι → ℤ)
    (j : ι) (s : Finset ι) (hj : j ∉ s) (w : ι → ℤ)
    (hw : ∀ r, 0 < ∑ k ∈ s, row d j r k * w k) :
    ∃ v : ι → ℤ, ∀ i, 0 < ∑ k ∈ insert j s, d i k * v k := by
  let a := fun i => d i j
  let c := fun i => ∑ k ∈ s, d i k * w k
  have hz : ∀ i, a i = 0 → 0 < c i := fun i hi => hw (.inl ⟨i, hi⟩)
  have hmix : ∀ p n, 0 < a p → a n < 0 → 0 < -a n * c p + a p * c n := by
    intro p n hp hn
    have h := hw (.inr ⟨(p, n), hp, hn⟩)
    simpa only [row, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  obtain ⟨x, m, hpos⟩ := interpolate a c hz hmix
  refine ⟨fun k => if k = j then x else m * w k, ?_⟩
  intro i
  simp only [Finset.sum_insert hj, if_pos rfl]
  have heq : ∑ k ∈ s, d i k * (if k = j then x else m * w k) = m * c i := by
    dsimp only [c]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_neg (show k ≠ j from fun h => hj (h ▸ hk))]
    ring
  rw [heq]
  exact hpos i

private theorem feasible [Fintype κ] (s : Finset ι) (d : κ → ι → ℤ)
    (h : ¬ ∃ l : List κ, l ≠ [] ∧ ∀ k ∈ s, (l.map (fun i => d i k)).sum = 0) :
    ∃ w : ι → ℤ, ∀ i, 0 < ∑ k ∈ s, d i k * w k := by
  classical
  induction s using Finset.induction_on generalizing κ with
  | empty =>
    refine ⟨fun _ => 0, fun i => False.elim (h ⟨[i], by simp, by simp⟩)⟩
  | @insert j s hj ih =>
    obtain ⟨w, hw⟩ := ih (row d j) (reduce_no_cancel d j s h)
    exact lift_weights d j s hj w hw

/-- The sum of row scores is the score of the coordinatewise sum,
including when the list repeats a row. -/
theorem total [Fintype ι] (d : κ → ι → ℤ) (w : ι → ℤ) (l : List κ) :
    (l.map (fun i => ∑ j, d i j * w j)).sum =
      ∑ j, (l.map (fun i => d i j)).sum * w j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]

/-- Strict integer Gordan alternative. A finite family of integer rows
admits signed integer weights giving every row a strictly positive score
if and only if no nonempty list of row indices, allowing repetitions,
has coordinatewise zero sum. -/
theorem gordan [Fintype ι] [Fintype κ] (d : κ → ι → ℤ) :
    (∃ w : ι → ℤ, ∀ i, 0 < ∑ j, d i j * w j) ↔
      ¬ ∃ l : List κ, l ≠ [] ∧ ∀ j, (l.map (fun i => d i j)).sum = 0 := by
  constructor
  · rintro ⟨w, hw⟩ ⟨l, hl, hzero⟩
    have hpos : 0 < (l.map (fun i => ∑ j, d i j * w j)).sum := by
      apply List.sum_pos
      · intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact hw i
      · simpa using hl
    rw [total] at hpos
    simp [hzero] at hpos
  · intro h
    exact feasible Finset.univ d (by simpa using h)

end R2D197.Alternative
