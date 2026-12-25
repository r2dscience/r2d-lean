import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# When do two separate reports recover a complete reading?

Count each complete continuation class once. Empty fibers count forbidden pairs.
Every additional entry in a nonempty fiber counts one lost joint distinction.
-/

namespace R2D204.Pairs

open Finset
variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

def ways (f : X → A × B) (p : A × B) : ℕ :=
  (univ.filter (fun x => f x = p)).card

def missing (f : X → A × B) : ℕ :=
  ∑ p, if ways f p = 0 then 1 else 0

def excess (f : X → A × B) : ℕ :=
  ∑ p, (ways f p - 1)

theorem sum_ways (f : X → A × B) :
    ∑ p, ways f p = Fintype.card X := by
  simpa [ways] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset X) univ f)

theorem balance (f : X → A × B) :
    Fintype.card X + missing f = Fintype.card A * Fintype.card B + excess f := by
  have local_eq (p : A × B) :
      ways f p + (if ways f p = 0 then 1 else 0) = 1 + (ways f p - 1) := by
    split <;> omega
  have s := sum_congr (s₁ := univ) rfl (fun p _ => local_eq p)
  simpa only [sum_add_distrib, sum_ways, sum_const, card_univ, Fintype.card_prod,
    nsmul_eq_mul, Nat.cast_id, mul_one, missing, excess] using s

omit [Fintype A] [Fintype B] in
theorem empty_iff (f : X → A × B) (p : A × B) :
    ways f p = 0 ↔ ¬ ∃ x, f x = p := by
  simp [ways, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem missing_zero_iff (f : X → A × B) :
    missing f = 0 ↔ Function.Surjective f := by
  classical
  unfold missing
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [empty_iff, Function.Surjective]

theorem excess_zero_iff (f : X → A × B) :
    excess f = 0 ↔ Function.Injective f := by
  simp only [excess, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_univ, forall_true_left, Nat.sub_eq_zero_iff_le, ways, card_le_one]
  constructor
  · intro h x y hxy
    exact h (f y) x (by simp [hxy]) y (by simp)
  · intro h p x hx y hy
    exact h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem exact_iff (f : X → A × B) :
    Function.Bijective f ↔ missing f = 0 ∧ excess f = 0 := by
  rw [missing_zero_iff, excess_zero_iff, and_comm]
  rfl

theorem balanced_defects (f : X → A × B)
    (ht : Fintype.card X = Fintype.card A * Fintype.card B) :
    missing f = excess f := by
  have h := balance f
  omega

omit [DecidableEq A] [DecidableEq B] in
theorem exact_count (f : X → A × B) (h : Function.Bijective f) :
    Fintype.card X = Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective f h)

/-- Two distinct complete rows at each diagonal position. -/
def diagonal (p : Bool × Bool) : Bool × Bool := (p.1, p.1)

theorem equal_totals_can_fail :
    Fintype.card (Bool × Bool) = Fintype.card Bool * Fintype.card Bool ∧
    missing diagonal = 2 ∧ excess diagonal = 2 := by
  decide

end R2D204.Pairs
