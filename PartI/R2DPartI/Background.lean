import R2DPartI.BinaryLegs
import R2DPartI.TerminalOrientation

/-!
# Background increments and the paired comparison

Two separate routes are recorded. A shared classification, read at two
resolutions, gives a sufficient model for P3 and P5. A common set of
compatible records alone leaves an exactly calculable correction to P5.
At no point is the background count defined using the observed loss.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.Background
open Realization BinaryLegs

/-- The number of actual records per formal pair. For an injective
presentation this is the fraction of pairs that are compatible. -/
def load (records leg background : ℝ) := records / (leg * background)

variable {R H L B A : ℝ}

/-- Exact error when the same count is presented by two different pairs
of labels. The two loads need not be one. -/
theorem residual (hr : 0 < R) (hh : 0 < H) (hl : 0 < L) (hb : 0 < B) (ha : 0 < A) :
    Real.log (A / B) + Real.log (L / H) =
    Real.log (load R H B) - Real.log (load R L A) := by
  unfold load
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hl.ne' hh.ne',
      Real.log_div hr.ne' (mul_pos hh hb).ne', Real.log_div hr.ne' (mul_pos hl ha).ne',
      Real.log_mul hh.ne' hb.ne', Real.log_mul hl.ne' ha.ne']
  ring

theorem equal_load_iff (hr : 0 < R) (hh : 0 < H) (hl : 0 < L) (hb : 0 < B) (ha : 0 < A) :
    SecondLaw (Real.log (A / B)) (L / H) ↔ load R H B = load R L A := by
  rw [SecondLaw, ← add_eq_zero_iff_eq_neg, residual hr hh hl hb ha, sub_eq_zero]
  exact ⟨Real.log_injOn_pos (div_pos hr (mul_pos hh hb)) (div_pos hr (mul_pos hl ha)),
    congrArg Real.log⟩

/-- Both coordinate projections cover all their labels in each
presentation. Both joint readings are injective. Only the first reading
forbids two formal pairs, so P5 fails even on the same two records. -/
theorem diagonal :
    ∃ (before : Bool → Bool × Bool) (after : Bool → Unit × Bool),
      Function.Injective before ∧ Function.Injective after ∧
      Function.Surjective (Prod.fst ∘ before) ∧ Function.Surjective (Prod.snd ∘ before) ∧
      Function.Surjective (Prod.fst ∘ after) ∧ Function.Surjective (Prod.snd ∘ after) ∧
      ¬ SecondLaw (Real.log ((Fintype.card Bool : ℝ) / Fintype.card Bool))
        ((Fintype.card Unit : ℝ) / Fintype.card Bool) := by
  refine ⟨fun x => (x,x), fun x => ((),x), fun _ _ e => congrArg Prod.snd e,
    fun _ _ e => congrArg Prod.snd e, fun x => ⟨x,rfl⟩, fun x => ⟨x,rfl⟩,
    fun _ => ⟨false,rfl⟩, fun x => ⟨x,rfl⟩, ?_⟩
  rw [background_cross_product (by simp) (by simp) (by simp) (by simp)]
  norm_num

/-- Distinct scales of repetition cancel. Both classifications must
be fixed in advance. The second comparison reverses the order in which
the two native classes are read. -/
theorem common_classes {U V S T High Low Before After : Type}
    [Fintype U] [Fintype V] [Fintype S] [Fintype T]
    [Fintype High] [Fintype Low] [Fintype Before] [Fintype After]
    [Nonempty U] [Nonempty V] [Nonempty S] [Nonempty T]
    (high : High ≃ U × S) (low : Low ≃ V × S)
    (before : Before ≃ V × T) (after : After ≃ U × T) :
    SecondLaw (Real.log ((Fintype.card After : ℝ) / Fintype.card Before))
      ((Fintype.card Low : ℝ) / Fintype.card High) := by
  rw [Fintype.card_congr after, Fintype.card_congr before,
    Fintype.card_congr low, Fintype.card_congr high]
  simp only [Fintype.card_prod, Nat.cast_mul]
  rw [background_cross_product (by positivity) (by positivity) (by positivity) (by positivity)]
  ring

/-- One independently designated paired landscape suffices for both
P3 and P5. The two copy types may have different sizes. -/
theorem paired_laws {i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    {S T High Low Before After : Type}
    [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    [Fintype High] [Fintype Low] [Fintype Before] [Fintype After]
    (high : High ≃ Central i k × S) (low : Low ≃ Opposed i k × S)
    (before : Before ≃ Opposed i k × T) (after : After ≃ Central i k × T) :
    FiniteEfficiency ((Fintype.card Low : ℝ) / Fintype.card High) i k ∧
    SecondLaw (Real.log ((Fintype.card After : ℝ) / Fintype.card Before))
      ((Fintype.card Low : ℝ) / Fintype.card High) ∧
    0 < Real.log ((Fintype.card After : ℝ) / Fintype.card Before) := by
  letI : Nonempty (Central i k) := Fintype.card_pos_iff.mp (central_pos i k)
  letI : Nonempty (Opposed i k) := Fintype.card_pos_iff.mp (opposed_pos hi hk)
  have three := from_pairs hi hk high low
  have five := common_classes high low before after
  exact ⟨three, five, (finite_background hi hk three five).1⟩

/-- P5 can hold while the identified P3 ratio fails and conversely. -/
theorem distinct_tests :
    (FiniteEfficiency (25 / 36) 5 5 ∧ ¬ SecondLaw (Real.log (1 / 1)) (25 / 36)) ∧
    (SecondLaw (Real.log (2 / 1)) (1 / 2) ∧ ¬ FiniteEfficiency (1 / 2) 5 5) := by
  rw [background_cross_product (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      background_cross_product (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [FiniteEfficiency, factor]

/-- Discrete raw counts give a stricter experimental check than sign.
The two positive scale factors need not be the same. -/
theorem integer_control {h l b a : ℕ}
    (hh : 0 < h) (hb : 0 < b) (ha : 0 < a)
    (three : FiniteEfficiency ((l : ℝ) / h) 5 5)
    (five : SecondLaw (Real.log ((a : ℝ) / b)) ((l : ℝ) / h)) :
    (∃ t : ℕ, 0 < t ∧ h = 36*t ∧ l = 25*t) ∧
    (∃ s : ℕ, 0 < s ∧ b = 25*s ∧ a = 36*s) := by
  have ratio : (l : ℝ) / h = 25/36 := by rw [show _ = _ from three]; norm_num [factor]
  have eq : (l : ℝ) * 36 = 25 * h :=
    (div_eq_div_iff (by positivity) (by norm_num)).mp ratio
  have pair : l * 36 = 25 * h := by exact_mod_cast eq
  rw [ratio, background_cross_product (by positivity) (by positivity)
      (by norm_num) (by norm_num)] at five
  have beq : a * 25 = 36 * b := by exact_mod_cast five
  exact ⟨⟨h/36, by omega, by omega, by omega⟩, ⟨a/36, by omega, by omega, by omega⟩⟩

open TerminalOrientation Returns

/-- A conditional route to openness. The background count must be a
single-valued read of the states of THIS path and each comparison must
use its given order. No claim identifies such a path as terminal. -/
theorem open_from_loss {M : Type} (p : Path M) (b : M → ℕ)
    (pos : ∀ m, 0 < b m) (η : Fin p.length → ℝ)
    (orient : ∀ j, 0 < η j ∧ η j ≤ 1)
    (loss : ∃ j, η j < 1)
    (link : ∀ j, SecondLaw (Real.log ((b (p.state j.succ) : ℝ) /
      b (p.state j.castSucc))) (η j)) : IsOpen p := by
  have hp (m : M) : 0 < (b m : ℝ) := by exact_mod_cast pos m
  apply (open_of_progress p (fun m => (b m : ℤ)) ?_ ?_).2
  · intro j
    have h := (background_sign (orient j).1 (orient j).2 (link j)).1
    have e := (Real.log_nonneg_iff (div_pos (hp _) (hp _))).mp h
    have d := (one_le_div (hp _)).mp e
    exact Int.ofNat_le.mpr (by exact_mod_cast d)
  · obtain ⟨j,hj⟩ := loss
    have h := (background_sign (orient j).1 (orient j).2 (link j)).2.2.mpr hj
    have e := (Real.log_pos_iff (div_pos (hp _) (hp _)).le).mp h
    have d := (one_lt_div (hp _)).mp e
    exact ⟨j, Int.ofNat_lt.mpr (by exact_mod_cast d)⟩

end R2D.PartI.Background
