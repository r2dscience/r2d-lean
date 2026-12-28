/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Return identities on one basis vector per admitted occupation record.

A coefficient w a b is the weight of a transfer from a source with a
marks to a target with b marks. An impossible move has weight zero.
The balance equation places both subtraction terms on the other side
so that its arithmetic is exact over natural numbers.
-/
namespace R2D.Addendum238.Models

abbrev Weight := Nat → Nat → Nat

/-- Transfer from the first mode to the second, then reverse it. -/
def back (w : Weight) (a b : Nat) := w a b * w (b+1) (a-1)

def Balance (w : Weight) (a b : Nat) : Prop :=
  back w a b + b = back w b a + a

/-- The orders xY and Yx both take two marks from B. -/
def CommonSource (w : Weight) (a b c : Nat) : Prop :=
  w b c * w (b-1) a = w b a * w (b-1) c

/-- The orders yX and Xy both send two marks to B. -/
def CommonTarget (w : Weight) (a b c : Nat) : Prop :=
  w a b * w c (b+1) = w c b * w a (b+1)

def Relations (w : Weight) (a b c : Nat) : Prop :=
  Balance w a b ∧ Balance w b c ∧ CommonSource w a b c ∧ CommonTarget w a b c

def unrestricted : Weight := fun a _ => a

/-- Cutting off the ordinary source weight at a full target. -/
def clipped (p : Nat) : Weight := fun a b => if b < p then a else 0

def binary : Weight := clipped 1

theorem unrestricted_balance (a b : Nat) : Balance unrestricted a b := by
  simp only [Balance, back, unrestricted, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm b a]
  omega

theorem unrestricted_relations (a b c : Nat) : Relations unrestricted a b c := by
  refine ⟨unrestricted_balance a b, unrestricted_balance b c, rfl, ?_⟩
  exact Nat.mul_comm a c

theorem binary_edge (a b : Nat) (ha : a ≤ 1) :
    binary a b = if a = 1 ∧ b = 0 then 1 else 0 := by
  unfold binary clipped
  split <;> split <;> omega

theorem binary_balance (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    Balance binary a b := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
    simp [Balance, back, binary, clipped]

theorem binary_relations (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    Relations binary a b c := by
  refine ⟨binary_balance a b ha hb, binary_balance b c hb hc, ?_, ?_⟩
  · have h : b-1 = 0 := by omega
    simp [CommonSource, h, binary, clipped]
  · simp [CommonTarget, binary, clipped]

/-- With total N = a+b and cap p, the lower bound for each mode is N−p
    (natural subtraction). Subtract it before using the source count. -/
def shifted (p : Nat) : Weight := fun a b => a - (a+b-p)

theorem shifted_min (p a b : Nat) : shifted p a b = min a (p-b) := by
  unfold shifted
  omega

theorem shifted_support (p a b : Nat) : 0 < shifted p a b ↔ 0 < a ∧ b < p := by
  rw [shifted_min]
  omega

theorem shifted_back (p a b : Nat) (ha : a ≤ p) :
    back (shifted p) a b = shifted p a b * (shifted p b a + 1) := by
  unfold back
  by_cases h : shifted p a b = 0
  · simp [h]
  · congr 1
    unfold shifted at *
    omega

theorem shifted_balance (p a b : Nat) (ha : a ≤ p) (hb : b ≤ p) :
    Balance (shifted p) a b := by
  unfold Balance
  rw [shifted_back p a b ha, shifted_back p b a hb, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
    Nat.mul_comm (shifted p b a) (shifted p a b)]
  have h : shifted p a b + b = shifted p b a + a := by
    unfold shifted
    omega
  omega

/-- With p ≥ 2, applying the same adjusted weights to each pair separately
    gives weights two and one at the common source (p−1,2,0). -/
theorem shifted_source_witness (p : Nat) (hp : 2 ≤ p) :
    shifted p 2 0 * shifted p (2-1) (p-1) = 2 ∧
    shifted p 2 (p-1) * shifted p (2-1) 0 = 1 := by
  have h₁ : shifted p 2 0 = 2 := by unfold shifted; omega
  have h₂ : shifted p (2-1) (p-1) = 1 := by unfold shifted; omega
  have h₃ : shifted p 2 (p-1) = 1 := by unfold shifted; omega
  have h₄ : shifted p (2-1) 0 = 1 := by unfold shifted; omega
  rw [h₁, h₂, h₃, h₄]
  decide

theorem shifted_three_fails (p : Nat) (hp : 2 ≤ p) :
    ¬ Relations (shifted p) (p-1) 2 0 := by
  rintro ⟨_, _, h, _⟩
  obtain ⟨e, f⟩ := shifted_source_witness p hp
  unfold CommonSource at h
  rw [e, f] at h
  contradiction

theorem clipped_returns (p : Nat) (hp : 2 ≤ p) :
    back (clipped p) p 1 = 2*p ∧ back (clipped p) 1 p = 0 := by
  have h₁ : 1 < p := by omega
  have h₂ : p-1 < p := by omega
  simp [back, clipped, h₁, h₂, Nat.mul_comm]

theorem clipped_fails (p : Nat) (hp : 2 ≤ p) :
    ¬ Balance (clipped p) p 1 := by
  obtain ⟨e, f⟩ := clipped_returns p hp
  unfold Balance
  rw [e, f]
  omega

end R2D.Addendum238.Models
