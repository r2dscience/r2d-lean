import R2DPartI.StableReading
import R2DPartI.Realization

/-!
# What further replacement can and cannot select

Given a fixed cut, two different partial records may have different
numbers of realizations ending at each continuation label. This module
tests the ratio for all subsequent counts readable at that cut. The
supply of possible continuations is kept separate from occurrences.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset
namespace R2D.PartI.ContinuationCounts
open StableReading Inherited Realization

variable {X M A : Type} [Fintype X]

def total (w f : X → ℕ) := ∑ x, w x * f x

/-- If further tests see only p, exactly the sums on the fibers of p
control all such tests. The weights can include native cross factors. -/
theorem through_label [Fintype M] (p : X → M) (u v : X → ℕ) :
    (∀ f : M → ℕ, total u (f ∘ p) = total v (f ∘ p)) ↔ push p u = push p v := by
  constructor
  · intro h
    funext m
    simpa [total,push] using h (fun y => if y = m then 1 else 0)
  · intro h f
    have regroup (w : X → ℕ) :
        total w (f ∘ p) = ∑ y, push p w y * f y := by
      unfold total push
      simp only [Function.comp_apply, sum_mul, ite_mul, zero_mul]
      rw [sum_comm (s := univ) (t := univ) (f := fun y x =>
        if p x = y then w x * f y else 0)]
      simp
    rw [regroup, regroup, h]

/-- If even one admissible kind of single extension can follow any
downstream restriction, the full test reduces to single-step totals
for each possible remaining label. This version allows every terminal
weight, including a test selecting one cut. -/
theorem all_lengths (ways : A → X → X → ℕ) (x y : X) (i k : ℕ) :
    (∀ a as f, k * iterate ways (a::as) f x = i * iterate ways (a::as) f y) ↔
      ∀ a z, k * ways a x z = i * ways a y z := by
  constructor
  · intro h a z
    simpa [iterate,extend] using h a [] (fun w => if w = z then 1 else 0)
  · intro rows a as f
    simp only [iterate, extend, mul_sum, ← mul_assoc, rows]

/-- The condition for all positive terminal counts is equally strong.
Subtract the all-single profile from the one-extra profile. -/
theorem positive_only (ways : A → X → X → ℕ) (x y : X) (i k : ℕ) :
    (∀ a (f : X → ℕ), (∀ u, 0 < f u) →
      k * extend ways a f x = i * extend ways a f y) ↔
      ∀ a z, k * ways a x z = i * ways a y z := by
  constructor
  · intro h a z
    have base := h a (fun _ => 1) (by simp)
    have inc := h a (fun w => 1 + if w = z then 1 else 0) (by intro w; simp)
    have split (w : X) : extend ways a (fun u => 1 + if u = z then 1 else 0) w =
        extend ways a (fun _ => 1) w + ways a w z := by
      simp [extend, mul_add, sum_add_distrib]
    rw [split, split, mul_add, mul_add, base] at inc
    exact Nat.add_left_cancel inc
  · intro rows a f _
    exact (all_lengths ways x y i k).mpr rows a [] f

/-- If the proposed ratio agrees for every positive suffix on every
label, it agrees after every finite further replacement. -/
theorem complete_iff (ways : A → X → X → ℕ) (x y : X) (i k : ℕ) :
    (∀ a as f, k * iterate ways (a::as) f x = i * iterate ways (a::as) f y) ↔
    (∀ a (f : X → ℕ), (∀ u, 0 < f u) →
      k * extend ways a f x = i * extend ways a f y) :=
  (all_lengths ways x y i k).trans (positive_only ways x y i k).symm

end R2D.PartI.ContinuationCounts
