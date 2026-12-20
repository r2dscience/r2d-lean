import R2DPartI.StableReading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Recovering occupancy from unlabeled counts of permitted continuations

An enclosing comparison requires between 1 and m of N places in class
B, with N ≥ 2m+1. For a strict A majority with B present one takes
m = floor ((N-1)/2). At each comparison a single place changes
class. Every such choice is counted once if it stays within the same
enclosing relation. We count admissible continuations, not observed
frequencies or trajectories of persistent microstates.

Only the TOTAL number of allowed continuations at each depth is read.
The test never asks which class supplied a particular change.
-/

set_option autoImplicit false
namespace R2D.PartI.MajorityDepth

/-- Number of branches from a configuration containing k places in B.
Outside the enclosing comparison no suffix is admitted. -/
def ways (N m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if 1 ≤ k ∧ k ≤ m then 1 else 0
  | d+1, k => if 1 ≤ k ∧ k ≤ m then
      k * ways N m d (k-1) + (N-k) * ways N m d (k+1)
    else 0

/-- Counts of paths first leaving at the lower and upper ends.
These are respectively d! and the product from N-m through N-m+d-1
in the range used below. -/
def lower : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1) * lower d

def upper (N m : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => (N-(m-d)) * upper N m d

variable {N m d k l : ℕ}

theorem lower_pos (d : ℕ) : 0 < lower d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem larger (majority : 2*m < N) (small : 2*d ≤ m) (hd : 0 < d) :
    lower d < upper N m d := by
  induction d with
  | zero => omega
  | succ n ih =>
    have weak : lower n ≤ upper N m n := by
      by_cases z : n = 0
      · subst n; exact le_rfl
      exact (ih (by omega) (by omega)).le
    rw [lower, upper]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show n+1 < N-(m-n) by omega)
      (lower_pos n)) (Nat.mul_le_mul_left _ weak)

private theorem combine (N k a : ℕ) (h : k ≤ N) :
    k * a + (N-k) * a = N * a := by rw [← Nat.add_mul, Nat.add_sub_of_le h]

/-- No way of reaching either excluded boundary in d steps. -/
theorem interior (hN : m ≤ N) (lo : d < k) (hi : k+d ≤ m) :
    ways N m d k = N^d := by
  induction d generalizing k with
  | zero => simp [ways, show 1 ≤ k by omega, show k ≤ m by omega]
  | succ d ih =>
    rw [ways, if_pos (by omega), ih (k := k-1) (by omega) (by omega),
      ih (k := k+1) (by omega) (by omega), combine _ _ _ (by omega), pow_succ']

theorem first_lower (hN : m ≤ N) (small : 2*d ≤ m) :
    ways N m d d + lower d = N^d := by
  induction d with
  | zero => simp [ways, lower]
  | succ d ih =>
    have prev := ih (by omega)
    have aux : ways N m d (d+1+1) = N^d := interior hN (by omega) (by omega)
    rw [ways, if_pos (by omega), Nat.add_sub_cancel, aux, lower, pow_succ']
    calc
      _ = (d+1) * (ways N m d d + lower d) + (N-(d+1)) * N^d := by ring
      _ = _ := by rw [prev, combine _ _ _ (by omega)]

theorem first_upper (hN : m ≤ N) (small : 2*d ≤ m) :
    ways N m d (m+1-d) + upper N m d = N^d := by
  induction d with
  | zero => simp [ways, upper]
  | succ d ih =>
    have prev := ih (by omega)
    have aux : ways N m d (m-d-1) = N^d := interior hN (by omega) (by omega)
    rw [show m+1-(d+1) = m-d by omega, ways, if_pos (by omega), aux,
      show m-d+1 = m+1-d by omega, upper, pow_succ']
    calc
      _ = (m-d) * N^d + (N-(m-d)) * (ways N m d (m+1-d) + upper N m d) := by ring
      _ = _ := by rw [prev, combine _ _ _ (by omega)]

/-- Two different B counts are separated as soon as the nearer
excluded boundary becomes reachable. When both boundaries are equally
near, the numbers of lost choices are strictly different. -/
theorem separates (majority : 2*m < N) (a : 1 ≤ k) (b : k < l) (c : l ≤ m) :
    let t := min k (m+1-l)
    1 ≤ t ∧ t ≤ m/2 ∧ ways N m t k ≠ ways N m t l := by
  have hN : m ≤ N := by omega
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rcases lt_trichotomy k (m+1-l) with lt|eq|gt
  · rw [min_eq_left lt.le, interior hN b (by omega)]
    have first := first_lower (d := k) hN (by omega)
    have pos := lower_pos k
    omega
  · rw [min_eq_left eq.le]
    have lo := first_lower (d := k) hN (by omega)
    have hi := first_upper (d := k) hN (by omega)
    rw [show m+1-k = l by omega] at hi
    have diff := larger (d := k) majority (by omega) a
    omega
  · rw [min_eq_right gt.le, interior hN gt (by omega)]
    have hi := first_upper (d := m+1-l) hN (by omega)
    rw [show m+1-(m+1-l) = l by omega] at hi
    have diff := larger (d := m+1-l) majority (by omega) (by omega)
    omega

/-- A common branch count through this many comparisons is enough.
The configurations themselves need not be the same. -/
theorem identifies (majority : 2*m < N) (hk : 1 ≤ k ∧ k ≤ m) (hl : 1 ≤ l ∧ l ≤ m) :
    (∀ d, 1 ≤ d → d ≤ m/2 → ways N m d k = ways N m d l) ↔ k = l := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  rcases lt_trichotomy k l with a|a|a
  · obtain ⟨p,q,r⟩ := separates majority hk.1 a hl.2
    exact (r (h _ p q)).elim
  · exact a
  · obtain ⟨p,q,r⟩ := separates majority hl.1 a hk.2
    exact (r (h _ p q).symm).elim

/-- Every shorter initial set of depths leaves a pair unresolved. -/
theorem sharp (hN : m ≤ N) (short : d < m/2) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ m ∧ ∀ e ≤ d, ways N m e i = ways N m e j := by
  refine ⟨d+1,d+2, by omega, by omega, by omega, ?_⟩
  intro e he
  rw [interior hN (k := d+1) (by omega) (by omega),
      interior hN (k := d+2) (by omega) (by omega)]

theorem five : ways 5 2 1 1 = 4 ∧ ways 5 2 1 2 = 2 := by decide +kernel

theorem nine : ways 9 4 1 2 = 9 ∧ ways 9 4 1 3 = 9 ∧
    ways 9 4 2 2 = 79 ∧ ways 9 4 2 3 = 51 := by decide +kernel

end R2D.PartI.MajorityDepth
