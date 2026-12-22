import R2DPartI.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two adjacent comparisons and a retained end-to-end calibration

These theorems concern positive magnitudes, with the outer interval
and inner recurrence ratio fixed across each candidate pair. The optional
end-to-end reading is a single ratio, not separate access to its inputs.
The directed count law is never assigned to a nondirectional background.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.OuterComparison
open R2D.PartI R2D.PartI.Carry

def span (u s q r : ℝ) := (u/s)/(q*r)

theorem canonical {u s q r : ℝ} (hu : 0 < u) (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) :
    Readings.imbalance s u 2 (fun i => if i = 0 then q else r) =
      Real.log (span u s q r) := by
  rw [Readings.imbalance_product _ _ hs.ne' hu.ne' (by
    intro i _
    split <;> assumption)]
  simp [Finset.prod_range_succ, abs_of_pos hu, abs_of_pos hs,span]

theorem fixed {u s t q r v : ℝ} (hu : 0 < u) (hs : 0 < s) (ht : 0 < t)
    (hq : 0 < q) (hr : 0 < r) (hv : 0 < v) :
    span u s q r = span u t q v ↔ s*r = t*v := by
  unfold span
  field_simp
  rw [or_iff_left hu.ne', mul_left_comm t q v, mul_left_comm s q r,
    mul_right_inj' hq.ne',eq_comm]

theorem rescale {s t r v : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s*r = t*v ↔ ∃ c : ℝ, 0 < c ∧ t = c*s ∧ v = r/c := by
  constructor
  · intro h
    exact ⟨t/s,div_pos ht hs, (div_mul_cancel₀ t hs.ne').symm, by
      field_simp
      linear_combination -h⟩
  · rintro ⟨c,hc,rfl,rfl⟩
    field_simp
    ring

/-- The directed law requires proportional variation of the
enclosing product when the local asymmetry stays fixed. -/
theorem compensate {s t r v B B' : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hf : s*r = t*v) : B*r = B'*v ↔ B*t = B'*s := by
  have hv : v = s*r/t := (eq_div_iff ht.ne').mpr (by rw [hf,mul_comm])
  rw [hv]
  field_simp
  rw [mul_right_comm B r t, ← mul_assoc B' s r, mul_left_inj' hr.ne']

theorem one_fixes_both {s t r v : ℝ} (hs : 0 < s) (hr : 0 < r)
    (h : s*r = t*v) : s = t ↔ r = v := by
  constructor
  · rintro rfl
    exact mul_left_cancel₀ hs.ne' h
  · rintro rfl
    exact mul_right_cancel₀ hr.ne' h

/-- A read of the product may arise from an end-to-end comparison,
or from a completely different reference. -/
theorem recover_together {X Y : Type} (read : X → Y) (s r : X → ℝ)
    (hs : ∀ x, 0 < s x) (hr : ∀ x, 0 < r x)
    (h : Determines read (fun x => s x*r x)) :
    Determines read s ↔ Determines read r := by
  simp only [determines_iff] at *
  exact ⟨fun d x y e => (one_fixes_both (hs x) (hr x) (h x y e)).mp (d x y e),
    fun d x y e => (one_fixes_both (hs x) (hr x) (h x y e)).mpr (d x y e)⟩

/-- If only the end ratio is fixed, the right side also contains
the change in the uncalibrated reference factors. -/
theorem unfixed {u w s t q p r v : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : 0 < q) (hp : 0 < p) (hr : 0 < r) (hv : 0 < v) :
    span u s q r = span w t p v ↔ u*t*p*v = w*s*q*r := by
  unfold span
  field_simp
  simp only [mul_assoc]

end R2D.Proofs.OuterComparison
