import R2D197.Common
import R2D197.Reference

/-! # The distinction lost by counting separately -/

namespace R2D197.Matching

open Order

/-- The number of common settings placing all three labels in a given order. -/
def jointCount (q r : Order) := ((table q).filter fun t => decide (strict r t)).length

theorem intersection_sizes : jointCount abc abc = 3 ∧ jointCount acb abc = 1 := by
  decide

theorem pair_counts_insufficient :
    ¬ ∃ f : (ℕ × ℕ × ℕ) → Option ℕ,
      ∀ q, f (frequencies q) = some (jointCount q abc) := by
  intro h
  have e := (recoverable_iff frequencies (fun q => jointCount q abc)).mp h abc acb
    (same_pair_counts.1.trans same_pair_counts.2.symm)
  rw [intersection_sizes.1, intersection_sizes.2] at e
  contradiction

/-- Exactly two matchings share the middle, and four do not. -/
theorem class_sizes :
    (orders.filter fun q => decide (shared q)).length = 2 ∧
    (orders.filter fun q => decide (¬ shared q)).length = 4 := by decide

/-- There is an exact two-way partition of matchings by the possible orders. -/
theorem support_classes (M : ℤ) (h : 2 ≤ M) (q : Order) :
    support M q = if shared q then [abc,cba] else orders := by
  cases q <;> simp [support, orders, permitted_iff, h, shared, marks]

/-- Knowing all possible strict orders cannot identify the matching. -/
theorem all_orders_insufficient (M : ℤ) (h : 2 ≤ M) :
    ¬ ∃ f : List Order → Option Order, ∀ q, f (support M q) = some q := by
  intro hrec
  have e := (recoverable_iff (support M) id).mp hrec abc cba
    ((same_support M h abc cba).mpr (by decide))
  exact (by decide : abc ≠ cba) e

/-- Just one retained reference label distinguishes all six matchings. -/
theorem second_recovers (M : ℤ) (h : 2 ≤ M) :
    valid M 0 1 ∧ ∃ f : Triple → Option Order, ∀ q, f (counts M q 0 1) = some q := by
  refine ⟨by unfold valid; omega, ?_⟩
  apply (recoverable_iff (fun q => counts M q 0 1) id).mpr
  intro q q' he
  apply (second_alone M q' q).mp
  rw [← he]
  exact (second_alone M q q).mpr rfl

end R2D197.Matching
