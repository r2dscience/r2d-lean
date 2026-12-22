import R2DProofs.Span

/-!
# What a finite comparison of repeated units implies for both horizons

Each axis is tested against the same enclosing span, using the same
capacity per comparison. This is a task for two reference readings.
It does not assert a shared total of b+1 joint states, or that every
physical observer implements this task.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.MetricRead
open R2D.Proofs Span Horizons Filter

def Both (b d r : ℕ) :=
  CanCompare b (max d r) d ∧ CanCompare b (max d r) r

def OnlyFirst (b d r : ℕ) :=
  CanCompare b (max d r) d ∧ ¬ CanCompare b (max d r) r

variable {d r b : ℕ}

theorem axis (hd : 0 < d) (hb : 0 < b) (r : ℕ) :
    CanCompare b (max d r) d ↔ r ≤ b*d := by
  rw [compare_iff _ _ hd,max_le_iff, and_iff_right (by simpa using Nat.mul_le_mul_right d hb)]

theorem both_iff (hd : 0 < d) (hr : 0 < r) (hb : 0 < b) :
    Both b d r ↔ r ≤ b*d ∧ d ≤ b*r := by
  unfold Both
  rw [axis hd hb,max_comm d r,axis hr hb]

theorem first_iff (hd : 0 < d) (hr : 0 < r) (hb : 0 < b) :
    OnlyFirst b d r ↔ b*r < d := by
  unfold OnlyFirst
  rw [axis hd hb,max_comm d r,axis hr hb,not_le]
  have a : r ≤ b*r := by simpa using Nat.mul_le_mul_right r hb
  have c : d ≤ b*d := by simpa using Nat.mul_le_mul_right d hb
  exact ⟨And.right,fun h => ⟨a.trans (h.le.trans c),h⟩⟩

/-- Equalities of observations when the only retained distinctions are
binary comparison results on the two axes. -/
def record (b d r : ℕ) (x : Record) :=
  (CanCompare b (max d r) d ∧ x.1 = true, CanCompare b (max d r) r ∧ x.2 = true)

theorem same_comparisons (hd : 0 < d) (hr : 0 < r) (b : ℕ) (x y : Record) :
    record b d r x = record b d r y ↔
      tests (b*d) (b*r) (max d r) x = tests (b*d) (b*r) (max d r) y := by
  have hmax : 0 < max d r := lt_of_lt_of_le hd (le_max_left _ _)
  have bit (P : Prop) (a b : Bool) :
      (P ∧ a = true) = (P ∧ b = true) ↔ (P → a = b) := by
    cases a <;> cases b <;> simp
  rw [all_tests _ _ _ hmax]
  simp only [record,Prod.mk.injEq,bit,compare_iff b (max d r) hd,compare_iff b (max d r) hr]

variable (D R : ℕ → ℕ) (hd : ∀ n, 0 < D n) (hr : ∀ n, 0 < R n)
include hd hr

theorem gravitational :
    Tendsto (Relative.contrast D R) atTop atTop ↔
    ∀ b : ℕ, 0 < b → ∀ᶠ n in atTop, OnlyFirst b (D n) (R n) := by
  rw [Relative.growth D R hd hr]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  exact ⟨fun h => h.mono fun n e => (first_iff (hd n) (hr n) hb).mpr e,
    fun h => h.mono fun n e => (first_iff (hd n) (hr n) hb).mp e⟩

theorem quantum :
    Tendsto (Relative.contrast D R) atTop atBot ↔
    ∀ b : ℕ, 0 < b → ∀ᶠ n in atTop, OnlyFirst b (R n) (D n) := by
  rw [← gravitational R D hr hd]
  constructor
  · intro h
    simpa [Function.comp_def, Relative.contrast, neg_sub] using tendsto_neg_atBot_atTop.comp h
  · intro h
    simpa [Function.comp_def, Relative.contrast, neg_sub] using tendsto_neg_atTop_atBot.comp h

theorem joint (b n : ℕ) :
    Both b (D n) (R n) ↔ Relative.jointStage D R b n := by
  have hmax : 0 < max (D n) (R n) := lt_of_lt_of_le (hd n) (le_max_left _ _)
  rw [Both,compare_iff b _ (hd n),compare_iff b _ (hr n),
      Relative.jointStage, Horizons.thermal _ _ _ hmax,le_min_iff]

theorem thermal :
    (∃ b : ℕ, 0 < b ∧ ∀ᶠ n in atTop, Both b (D n) (R n)) ↔
      ∃ M : ℝ, ∀ᶠ n in atTop, |Relative.contrast D R n| ≤ M := by
  rw [← Relative.thermal_iff D R hd hr]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  exact ⟨fun h => h.mono fun n e => (joint D R hd hr b n).mp e,
    fun h => h.mono fun n e => (joint D R hd hr b n).mpr e⟩

/-- Both comparisons can remain possible under the very same divergence
when the enclosing record grows with the larger span. -/
theorem variable_capacity (n : ℕ) :
    Both (max (D n) (R n)) (D n) (R n) := by
  have b : 0 < max (D n) (R n) := lt_of_lt_of_le (hd n) (le_max_left _ _)
  apply (both_iff (hd n) (hr n) b).mpr
  have up (x : ℕ) (h : 0 < x) : max (D n) (R n) ≤ max (D n) (R n)*x := by
    simpa using Nat.mul_le_mul_left (max (D n) (R n)) h
  exact ⟨(le_max_right _ _).trans (up _ (hd n)),(le_max_left _ _).trans (up _ (hr n))⟩

end R2D.Proofs.MetricRead
