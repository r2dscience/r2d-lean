import R2D189.Counts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Shared comparison probes

Use exactly the same coordinates and weights for every partition of the finite domain.
A coordinate consists of an anchor and a nonempty tuple of further realizations.
The probe checks whether the tuple entirely misses the anchor's class.
-/

noncomputable section
namespace R2D189.Probes

open Finset
open scoped Classical

variable {Ω A B : Type*}

/-- Two equal fine labels always give equal coarse labels. -/
def Refines (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ a b, X b = X a → Y b = Y a

/-- A shared coordinate at level k. Only positive levels get a weight. -/
def probe (X : Ω → A) (a : Ω) {k : ℕ} (v : Fin k → Ω) : ℝ :=
  ∏ i, if X (v i) = X a then (0 : ℝ) else 1

theorem probe_eq (X : Ω → A) (a : Ω) {k : ℕ} (v : Fin k → Ω) :
    probe X a v = if ∀ i, X (v i) ≠ X a then 1 else 0 := by
  by_cases h : ∀ i, X (v i) ≠ X a
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun i _ => if_neg (h i))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (mem_univ i) (if_pos hi)

/-- Tests on individual pairs recover the entire equivalence relation. -/
theorem pair_tests_iff (X : Ω → A) (Y : Ω → B) :
    (∀ a b, probe X a (fun _ : Fin 1 => b) = probe Y a (fun _ : Fin 1 => b)) ↔
      (∀ a b, X b = X a ↔ Y b = Y a) := by
  constructor
  · intro h a b
    have h' := h a b
    by_cases hx : X b = X a <;> by_cases hy : Y b = Y a <;>
      simp [probe_eq, hx, hy] at h' ⊢
  · intro h a b
    simp only [probe_eq, ne_eq, h a b]

/-- The exponent cannot be recovered from binary differences. -/
theorem difference_power {X : Ω → A} {Y : Ω → B} (h : Refines X Y)
    (a : Ω) {k : ℕ} (v : Fin k → Ω) {q : ℝ} (hq : 1 ≤ q) :
    |probe X a v - probe Y a v| ^ q = probe X a v - probe Y a v := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  rw [probe_eq X, probe_eq Y]
  by_cases hy : ∀ i, Y (v i) ≠ Y a
  · have hx : ∀ i, X (v i) ≠ X a := fun i e => hy i (h a (v i) e)
    simp [hy, hx, Real.zero_rpow hq0]
  · by_cases hx : ∀ i, X (v i) ≠ X a <;> simp [hy, hx, Real.zero_rpow hq0]

variable [Fintype Ω]

/-- Class proportion, counting each realization once. -/
def share (X : Ω → A) (x : A) : ℝ :=
  ((univ.filter fun b => X b = x).card : ℝ) / Fintype.card Ω

/-- Mean log multiplicity ratio over the initial units. -/
def entropy (X : Ω → A) : ℝ :=
  (∑ a, -Real.log (share X (X a))) / Fintype.card Ω

/-- Grouping by labels gives the usual entropy formula. Empty labels contribute zero. -/
theorem entropy_grouped [Fintype A] (X : Ω → A) :
    entropy X = ∑ x, share X x * (-Real.log (share X x)) := by
  unfold entropy
  rw [← Finset.sum_fiberwise univ X, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  have e : (∑ a ∈ univ.filter (fun a => X a = x), -Real.log (share X (X a))) =
      ∑ _a ∈ univ.filter (fun a => X a = x), -Real.log (share X x) := by
    exact Finset.sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
  rw [e, Finset.sum_const, nsmul_eq_mul, mul_right_comm, ← div_eq_mul_inv]
  rfl

theorem share_bounds (X : Ω → A) (a : Ω) : 0 < share X (X a) ∧ share X (X a) ≤ 1 := by
  haveI : Nonempty Ω := ⟨a⟩
  have hcard : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : 0 < (univ.filter fun b => X b = X a).card :=
    Finset.card_pos.mpr ⟨a, by simp⟩
  unfold share
  refine ⟨div_pos (by exact_mod_cast h) hcard, (div_le_one hcard).mpr ?_⟩
  exact_mod_cast (Finset.card_filter_le univ (fun b => X b = X a)).trans_eq
    Finset.card_univ

/-- Among ordered lists of length k, a fraction (1-p)^k avoids a given class. -/
theorem fraction_passing (X : Ω → A) (a : Ω) (k : ℕ) :
    (∑ v : Fin k → Ω, probe X a v) / (Fintype.card Ω : ℝ) ^ k =
      (1 - share X (X a)) ^ k := by
  haveI : Nonempty Ω := ⟨a⟩
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e :
      (∑ b, if X b = X a then (0 : ℝ) else 1) =
        (Fintype.card Ω : ℝ) - (univ.filter fun b => X b = X a).card := by
    calc
      _ = ∑ b, ((1 : ℝ) - if X b = X a then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        split <;> simp
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_boole]; simp
  unfold probe
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Ω)
    (fun _ b => if X b = X a then (0 : ℝ) else 1)]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← div_pow, sub_div, div_self hcard]
  rfl

/-- The series starts at level n + 1, so no zero-length tuple enters. -/
def level (X : Ω → A) (n : ℕ) : ℝ :=
  (∑ a, ((∑ v : Fin (n + 1) → Ω, probe X a v) / (Fintype.card Ω : ℝ) ^ (n + 1)) /
    (n + 1 : ℝ)) / Fintype.card Ω

/-- Weight each ordered tuple and its anchor by 1 / ((n + 1) * N^(n + 2)). -/
def gapLevel (X : Ω → A) (Y : Ω → B) (q : ℝ) (n : ℕ) : ℝ :=
  (∑ a, ((∑ v : Fin (n + 1) → Ω, |probe X a v - probe Y a v| ^ q) /
    (Fintype.card Ω : ℝ) ^ (n + 1)) / (n + 1 : ℝ)) / Fintype.card Ω

/-- Convergence and identification of the entire weighted series. -/
theorem hasSum_level (X : Ω → A) : HasSum (level X) (entropy X) := by
  unfold level entropy
  simp only [fraction_passing]
  apply HasSum.div_const
  apply hasSum_sum
  intro a _
  obtain ⟨hp, hp'⟩ := share_bounds X a
  have h : |1 - share X (X a)| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp')]
    exact sub_lt_self _ hp
  simpa only [sub_sub_cancel] using Real.hasSum_pow_div_log_of_abs_lt_one h

theorem gapLevel_eq {X : Ω → A} {Y : Ω → B} (h : Refines X Y)
    {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    gapLevel X Y q n = level X n - level Y n := by
  simp only [gapLevel, level, difference_power h _ _ hq, Finset.sum_sub_distrib, sub_div]

/-- The very same coordinates recover all the nested differences for every real q ≥ 1. -/
theorem nested_power {X : Ω → A} {Y : Ω → B} (h : Refines X Y)
    {q : ℝ} (hq : 1 ≤ q) :
    HasSum (gapLevel X Y q) (entropy X - entropy Y) := by
  rw [show gapLevel X Y q = fun n => level X n - level Y n from funext (gapLevel_eq h hq)]
  exact (hasSum_level X).sub (hasSum_level Y)

/-- Entropy as the sum of powered absolute coordinates, including q = 2. -/
theorem radial_power (X : Ω → A) {q : ℝ} (hq : 1 ≤ q) :
    HasSum (fun n : ℕ =>
      (∑ a, ((∑ v : Fin (n + 1) → Ω, |probe X a v| ^ q) /
        (Fintype.card Ω : ℝ) ^ (n + 1)) / (n + 1 : ℝ)) / Fintype.card Ω)
      (entropy X) := by
  have e (a : Ω) (k : ℕ) (v : Fin k → Ω) : |probe X a v| ^ q = probe X a v := by
    rw [probe_eq]
    split <;> simp [Real.zero_rpow (lt_of_lt_of_le zero_lt_one hq).ne']
  simp only [e]
  exact hasSum_level X


/-- The mean negative log class proportion is the count difference used by the other modules. -/
theorem entropy_eq_count {E C : Type} [Fintype E] [Nonempty E] (X : E → C) :
    entropy X = R2D189.entropy X := by
  have hN : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e (a : E) : -Real.log (share X (X a)) =
      Real.log (Fintype.card E) - Real.log (size X a) := by
    have hs : (0 : ℝ) < size X a := Nat.cast_pos.mpr (size_pos X a)
    have he : size X a = (univ.filter fun b => X b = X a).card := Fintype.card_subtype _
    rw [share, ← he, Real.log_div hs.ne' hN, neg_sub]
  unfold entropy R2D189.entropy Average.avg
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    sub_div, mul_div_cancel_left₀ _ hN]
end R2D189.Probes
