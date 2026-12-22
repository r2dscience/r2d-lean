import R2DFormalGen.Profiles
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace R2DFormalGen.BambooCounts
open R2DFormalGen.Profiles

/-- One counted pair per first width. The admissible first widths form an
    integer interval at fixed h. No enumeration of the subordinate pairs. -/
def fiber (n h : Nat) : Finset Nat :=
  Finset.Icc (max 1 (h-n)) (min n (h-1))

theorem fiber_iff (n h a : Nat) :
    a ∈ fiber n h ↔ ∃ b, Radial n a h b := by
  simp only [fiber, Finset.mem_Icc]
  constructor
  · intro ha
    refine ⟨h-a, ?_⟩
    unfold Radial
    omega
  · rintro ⟨b,hb⟩
    unfold Radial at hb
    omega

theorem fiber_count (n h : Nat) :
    (fiber n h).card = min n (h-1)+1-max 1 (h-n) := by
  simp [fiber]

/-- Rising and falling sizes of the joint fibers. -/
theorem fiber_rise {n k : Nat} (hk : 1≤k ∧ k≤n) :
    (fiber n (k+1)).card = k := by
  rw [fiber_count]
  omega

theorem fiber_fall {n k : Nat} (hk : 1≤k ∧ k≤n) :
    (fiber n (2*n+1-k)).card = k := by
  rw [fiber_count]
  omega

/-- The square-sized joins of the rising/falling triangular fibers. -/
theorem triangular_sum_closed (n : Nat) :
    3 * (n*n + 2 * (∑ k ∈ Finset.range n, k*k)) = 2*n*n*n+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      3 * ((n+1)*(n+1) + 2*((∑ k ∈ Finset.range n, k*k)+n*n)) =
        3*(n*n+2*(∑ k ∈ Finset.range n,k*k)) + (6*n*n+6*n+3) := by ring
      _ = 2*(n+1)*(n+1)*(n+1)+(n+1) := by rw [ih]; ring

#print axioms fiber_iff
#print axioms fiber_count
#print axioms fiber_rise
#print axioms fiber_fall
#print axioms triangular_sum_closed
end R2DFormalGen.BambooCounts
