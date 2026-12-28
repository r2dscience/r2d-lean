/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Binary replacement at a constant scalar background, and a second
example in which background doubles only at complete pairs.
-/
namespace R2D229.Phases

def reading (k n : Nat) := n % 2^k

def phase (j n : Nat) := (n / 2^j) % 2

theorem one_more_level (k n : Nat) :
    reading (k+1) n = reading k n + 2^k * phase k n := by
  unfold reading phase
  rw [Nat.pow_succ, Nat.mod_mul]

theorem coarsen (k n : Nat) : reading (k+1) n / 2 = reading k (n/2) := by
  unfold reading
  rw [Nat.pow_succ, Nat.mod_mul_left_div_self]

theorem both_positions (k n : Nat) :
    reading (k+1) (2*n) / 2 = reading k n ∧
    reading (k+1) (2*n+1) / 2 = reading k n := by
  rw [coarsen, coarsen, show 2*n / 2 = n by omega, show (2*n+1)/2 = n by omega]
  exact ⟨rfl, rfl⟩

theorem neighbors (n : Nat) : reading 1 n ≠ reading 1 (n+1) := by
  unfold reading
  omega

theorem finite_resolution (k n : Nat) : reading k n < 2^k :=
  Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem positions (k n : Nat) (h : n < 2^k) : reading k n = n :=
  Nat.mod_eq_of_lt h

theorem collision (k : Nat) : ∃ m n, m ≠ n ∧ reading k m = reading k n := by
  refine ⟨0, 2^k, Nat.ne_of_lt (Nat.pow_pos (by decide)), ?_⟩
  simp [reading]

theorem finite_separation {m n : Nat} (h : m ≠ n) : ∃ k, reading k m ≠ reading k n := by
  have b : m+n < 2^(m+n) := Nat.lt_two_pow_self
  refine ⟨m+n, ?_⟩
  rwa [positions _ _ (by omega : m < 2^(m+n)), positions _ _ (by omega : n < 2^(m+n))]

def paired (n : Nat) := 2^(n/2)

theorem pairs (n : Nat) :
    paired (2*n) = 2^n ∧ paired (2*n+1) = 2^n ∧ paired (2*n+2) = 2 * 2^n := by
  unfold paired
  rw [show 2*n / 2 = n by omega, show (2*n+1)/2 = n by omega,
      show (2*n+2)/2 = n+1 by omega, Nat.pow_succ, Nat.mul_comm]
  exact ⟨rfl, rfl, rfl⟩

theorem paired_iff (m n : Nat) : paired m = paired n ↔ m/2 = n/2 := by
  unfold paired
  constructor
  · intro e
    have h₁ := Nat.pow_lt_pow_iff_right (by decide : 1 < 2) (n := n/2) (m := m/2)
    have h₂ := Nat.pow_lt_pow_iff_right (by decide : 1 < 2) (n := m/2) (m := n/2)
    omega
  · exact fun h => by rw [h]

theorem exact_with_phase (m n : Nat) :
    (paired m = paired n ∧ reading 1 m = reading 1 n) ↔ m = n := by
  rw [paired_iff]
  unfold reading
  omega

theorem failure_of_substitution :
    paired 0 = paired 1 ∧ paired (0+1) ≠ paired (1+1) := by decide

end R2D229.Phases
