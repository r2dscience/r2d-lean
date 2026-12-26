import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Retaining passage identity

Sections 212.10–12. Each observation contributes a residual y and a fitted
response d. The constructors below derive the statistics from finite rows,
then combine them without giving a singleton passage the weight of a long one.
A zero response gives a constant score and imposes no restriction.
-/

namespace R2D212.Passage
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

/-- A finite sum of squared residuals, with its quadratic and linear data. -/
structure Scores where
  n : ℕ
  raw : ℝ → ℝ
  weight : ℝ
  cross : ℝ
  nonneg : ∀ x, 0 ≤ raw x
  weight_nonneg : 0 ≤ weight
  empty_weight : n = 0 → weight = 0
  zero_cross : weight = 0 → cross = 0
  change : ∀ x a, raw x - raw a = weight * (x^2 - a^2) - cross * (2 * (x - a))

variable {I J K : Type*}

/-- Each index is one reading. Its parameter response is y i - x * d i. -/
def rows (s : Finset I) (y d : I → ℝ) : Scores where
  n := s.card
  raw x := ∑ i ∈ s, (y i - x * d i)^2
  weight := ∑ i ∈ s, d i ^ 2
  cross := ∑ i ∈ s, y i * d i
  nonneg _ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  weight_nonneg := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  empty_weight h := by rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
  zero_cross h := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := s) (f := fun i => d i ^ 2) (fun _ _ => sq_nonneg _)).mp h
    exact Finset.sum_eq_zero fun i hi => by rw [sq_eq_zero_iff.mp (hz i hi), mul_zero]
  change x a := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pool the readings by adding unnormalized sums. -/
def pool (s : Finset J) (p : J → Scores) : Scores where
  n := ∑ j ∈ s, (p j).n
  raw x := ∑ j ∈ s, (p j).raw x
  weight := ∑ j ∈ s, (p j).weight
  cross := ∑ j ∈ s, (p j).cross
  nonneg x := Finset.sum_nonneg fun j _ => (p j).nonneg x
  weight_nonneg := Finset.sum_nonneg fun j _ => (p j).weight_nonneg
  empty_weight h := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := s) (f := fun j => (p j).n) (fun _ _ => Nat.zero_le _)).mp h
    exact Finset.sum_eq_zero fun j hj => (p j).empty_weight (hz j hj)
  zero_cross h := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := s) (f := fun j => (p j).weight) (fun j _ => (p j).weight_nonneg)).mp h
    exact Finset.sum_eq_zero fun j hj => (p j).zero_cross (hz j hj)
  change x a := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (p j).change x a

/-- Closed interval centered on b with the reference a as an endpoint. -/
def window (b a x : ℝ) : Prop := b - |b - a| ≤ x ∧ x ≤ b + |b - a|

namespace Scores

def center (p : Scores) : ℝ := p.cross / p.weight
def rms (p : Scores) (x : ℝ) : ℝ := Real.sqrt (p.raw x / p.n)
def gain (p : Scores) : ℝ := Real.sqrt (p.weight / p.n)

theorem size_pos (p : Scores) (hw : 0 < p.weight) : 0 < (p.n : ℝ) := by
  have hn : 0 < p.n := Nat.pos_of_ne_zero fun h => hw.ne' (p.empty_weight h)
  exact Nat.cast_pos.mpr hn

theorem weight_center (p : Scores) : p.weight * p.center = p.cross := by
  by_cases h : p.weight = 0
  · rw [h, zero_mul, p.zero_cross h]
  exact mul_div_cancel₀ _ h

theorem rms_sq (p : Scores) (x : ℝ) : p.rms x ^ 2 = p.raw x / p.n :=
  Real.sq_sqrt (div_nonneg (p.nonneg x) (Nat.cast_nonneg _))

theorem gain_sq (p : Scores) : p.gain ^ 2 = p.weight / p.n :=
  Real.sq_sqrt (div_nonneg p.weight_nonneg (Nat.cast_nonneg _))

theorem recover_weight (p : Scores) : (p.n : ℝ) * p.gain^2 = p.weight := by
  rw [p.gain_sq]
  by_cases hn : p.n = 0
  · rw [p.empty_weight hn, zero_div, mul_zero]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)

theorem gain_zero_iff (p : Scores) : p.gain = 0 ↔ p.weight = 0 := by
  constructor
  · intro h
    exact p.recover_weight.symm.trans (by rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero])
  intro h
  rw [gain, h, zero_div, Real.sqrt_zero]

theorem inactive (p : Scores) (h : p.weight = 0) (x a : ℝ) : p.rms x = p.rms a := by
  have hh := p.change x a
  rw [h, p.zero_cross h, zero_mul, zero_mul, sub_zero] at hh
  rw [rms, rms, sub_eq_zero.mp hh]

theorem square_difference (p : Scores) (x a : ℝ) :
    p.raw x - p.raw a = p.weight * ((x - p.center)^2 - (a - p.center)^2) := by
  rw [p.change, ← p.weight_center]
  ring

/-- Equation (212.19) also holds for constant and empty passages. -/
theorem rms_difference (p : Scores) (x a : ℝ) :
    p.rms x ^ 2 - p.rms a ^ 2 = p.gain ^ 2 * ((x - p.center)^2 - (a - p.center)^2) := by
  rw [p.rms_sq, p.rms_sq, p.gain_sq, ← sub_div, p.square_difference, div_mul_eq_mul_div]

theorem no_worse_iff (p : Scores) (hw : 0 < p.weight) (x a : ℝ) :
    p.rms x ≤ p.rms a ↔ window p.center a x := by
  rw [rms, rms, Real.sqrt_le_sqrt_iff (div_nonneg (p.nonneg a) (Nat.cast_nonneg _)),
    div_le_div_iff_of_pos_right (p.size_pos hw), ← sub_nonpos, p.square_difference,
    ← mul_zero p.weight, mul_le_mul_left hw, sub_nonpos, sq_le_sq, abs_sub_comm a,
    abs_le, window]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem center_minimizes (p : Scores) (x : ℝ) : p.rms p.center ≤ p.rms x := by
  rcases p.weight_nonneg.eq_or_lt with h | h
  · exact (p.inactive h.symm _ _).le
  rw [p.no_worse_iff h, window]
  exact ⟨sub_le_self _ (abs_nonneg _), le_add_of_nonneg_right (abs_nonneg _)⟩

end Scores

/-- Equation (212.16) for the empirical inner product of a nonempty passage. -/
theorem center_rows (s : Finset I) (y d : I → ℝ) :
    (rows s y d).center =
    ((∑ i ∈ s, y i * d i) / s.card) / (rows s y d).gain ^ 2 := by
  rw [Scores.gain_sq]
  by_cases h : s.card = 0
  · rw [Finset.card_eq_zero.mp h]
    simp [Scores.center, rows]
  change _ = (_ / (s.card : ℝ)) / (_ / (s.card : ℝ))
  rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr h : (s.card : ℝ) ≠ 0)]
  rfl

/-- Equation (212.18). This center uses reading counts and squared gains. -/
theorem pooled_center (s : Finset J) (p : J → Scores) :
    (pool s p).center =
    (∑ j ∈ s, (p j).n * (p j).gain ^ 2 * (p j).center) /
    (∑ j ∈ s, (p j).n * (p j).gain ^ 2) := by
  simp only [Scores.recover_weight, Scores.weight_center]
  rfl

def eachCount (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores) (a : ℝ) : ℕ :=
  (labels.filter fun i => ∀ j ∈ s, (p j).rms (v i) ≤ (p j).rms a).card

def pooledCount (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores) (a : ℝ) : ℕ :=
  (labels.filter fun i => (pool s p).rms (v i) ≤ (pool s p).rms a).card

theorem every_passage_iff (s : Finset J) (p : J → Scores) (a x : ℝ) :
    (∀ j ∈ s, (p j).rms x ≤ (p j).rms a) ↔
    (∀ j ∈ s, 0 < (p j).weight → window (p j).center a x) := by
  constructor
  · exact fun h j hj hw => ((p j).no_worse_iff hw x a).mp (h j hj)
  intro h j hj
  rcases (p j).weight_nonneg.eq_or_lt with hz | hw
  · exact ((p j).inactive hz.symm _ _).le
  exact ((p j).no_worse_iff hw x a).mpr (h j hj hw)

/-- Count labels, even when several labels have the same parameter. -/
theorem each_count (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores) (a : ℝ) :
    eachCount labels v s p a =
    (labels.filter fun i => ∀ j ∈ s, 0 < (p j).weight → window (p j).center a (v i)).card := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun i _ => every_passage_iff s p a (v i)

theorem pooled_count (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores)
    (a : ℝ) (h : 0 < (pool s p).weight) :
    pooledCount labels v s p a =
    (labels.filter fun i => window (pool s p).center a (v i)).card := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun i _ => (pool s p).no_worse_iff h (v i) a

/-- Passage comparisons imply the pooled comparison for the same labels. -/
theorem each_le_pooled (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores)
    (a : ℝ) : eachCount labels v s p a ≤ pooledCount labels v s p a := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, h⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro j hj
  rcases (p j).weight_nonneg.eq_or_lt with hz | hw
  · have hh := (p j).change (v i) a
    rw [← sub_nonpos, hh, hz.symm, (p j).zero_cross hz.symm, zero_mul, zero_mul, sub_zero]
  have he := h j hj
  rw [Scores.rms, Scores.rms,
    Real.sqrt_le_sqrt_iff (div_nonneg ((p j).nonneg a) (Nat.cast_nonneg _)),
    div_le_div_iff_of_pos_right ((p j).size_pos hw)] at he
  exact he

/-- Corollary 212.8.1. The two witnesses may coincide. -/
theorem bracket_singleton (s : Finset J) (p : J → Scores) (a x : ℝ)
    (low : ∃ j ∈ s, 0 < (p j).weight ∧ (p j).center ≤ a)
    (high : ∃ j ∈ s, 0 < (p j).weight ∧ a ≤ (p j).center) :
    (∀ j ∈ s, (p j).rms x ≤ (p j).rms a) ↔ x = a := by
  constructor
  · intro h
    obtain ⟨i, hi, wi, li⟩ := low
    obtain ⟨j, hj, wj, rj⟩ := high
    have h₁ := (((p i).no_worse_iff wi x a).mp (h i hi)).2
    have h₂ := (((p j).no_worse_iff wj x a).mp (h j hj)).1
    rw [abs_of_nonpos (sub_nonpos.mpr li)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr rj)] at h₂
    linarith
  rintro rfl j _
  exact le_rfl

theorem bracket_count (labels : Finset K) (v : K → ℝ) (s : Finset J) (p : J → Scores) (a : ℝ)
    (low : ∃ j ∈ s, 0 < (p j).weight ∧ (p j).center ≤ a)
    (high : ∃ j ∈ s, 0 < (p j).weight ∧ a ≤ (p j).center) :
    eachCount labels v s p a = (labels.filter fun i => v i = a).card := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun i _ => bracket_singleton s p a (v i) low high

end
end R2D212.Passage
