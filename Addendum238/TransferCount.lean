/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Arithmetic of the single-mode transfer test.

The dimension inequality and the cross-product test at a last occupied
level enter as hypotheses. Their derivation from transfer maps, the
matrix entries and the physical identification are external to this file.
The proof below works for an arbitrary sequence of natural dimensions.
-/
namespace R2D.Addendum238.TransferCount

/-- Any table that factors as a column times a row has equal cross products. -/
theorem rank_one_cross {α : Type} [Mul α]
    [Std.Associative (α := α) (· * ·)] [Std.Commutative (α := α) (· * ·)]
    (a b c d : α) : (a*c)*(b*d) = (a*d)*(b*c) := by
  ac_rfl

/-- Cross products of the table with rows (2(p−1), p−1) and (p−1, p). -/
def Cross (p : Nat) : Prop := (2*(p-1))*p = (p-1)*(p-1)

/-- The additive form fixes the sign even before natural subtraction. -/
theorem products (p : Nat) :
    (2*(p-1))*p = (p-1)*(p-1) + (p-1)*(p+1) := by
  cases p with
  | zero => decide
  | succ q =>
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    rw [Nat.mul_assoc]
    simp only [Nat.mul_add q, Nat.mul_one]
    omega

theorem determinant (p : Nat) :
    (2*(p-1))*p - (p-1)*(p-1) = (p-1)*(p+1) := by
  rw [products]
  omega

theorem cross_iff_one {p : Nat} (hp : 0 < p) : Cross p ↔ p = 1 := by
  constructor
  · intro h
    have eq := determinant p
    unfold Cross at h
    rw [h, Nat.sub_self] at eq
    have hz := Nat.mul_eq_zero.mp eq.symm
    omega
  · rintro rfl
    rfl

/-- Arithmetic consequences supplied by the isolated-mode comparison. -/
structure Transfer (d : Nat → Nat) : Prop where
  vacuum : d 0 = 1
  single : d 1 = 1
  injection : ∀ n, d (n+1) ≤ d n
  last : ∀ p, 0 < p → 0 < d p → d (p+1) = 0 → d p = 1 → Cross p

/-- Only the vacuum and one occurrence are admitted. -/
def binary (n : Nat) : Nat := if n ≤ 1 then 1 else 0

/-- Every occupancy is admitted with one expression. -/
def repeatable (_ : Nat) : Nat := 1

variable {d : Nat → Nat}

theorem at_most_one (T : Transfer d) (n : Nat) : d n ≤ 1 := by
  induction n with
  | zero => exact Nat.le_of_eq T.vacuum
  | succ n ih => exact Nat.le_trans (T.injection n) ih

theorem last_is_one (T : Transfer d) {p : Nat}
    (hp : 0 < d p) (hz : d (p+1) = 0) : p = 1 := by
  have pos : 0 < p := by
    cases p with
    | zero => exact False.elim (Nat.one_ne_zero (T.single.symm.trans hz))
    | succ n => exact Nat.succ_pos n
  have bound := at_most_one T p
  exact (cross_iff_one pos).mp (T.last p pos hp hz (by omega))

/-- Beyond the first comparison, a dimension can never drop. -/
theorem stable (T : Transfer d) (n : Nat) : d (n+2) = d 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := T.injection (n+2)
    have b := at_most_one T (n+2)
    by_cases e : d (n+2) = d (n+2+1)
    · exact e.symm.trans ih
    · have impossible : n+2 = 1 := last_is_one T (p := n+2) (by omega) (by omega)
      omega

theorem dichotomy (T : Transfer d) : d = binary ∨ d = repeatable := by
  have b := at_most_one T 2
  by_cases h : d 2 = 0
  · left
    funext n
    match n with
    | 0 => exact T.vacuum
    | 1 => exact T.single
    | n+2 => simpa [binary, h] using stable T n
  · right
    funext n
    match n with
    | 0 => exact T.vacuum
    | 1 => exact T.single
    | n+2 => exact (stable T n).trans (by unfold repeatable; omega)

theorem absent_forces_binary (T : Transfer d) (missing : ∃ n, d n = 0) :
    d = binary := by
  rcases dichotomy T with hd | hd
  · exact hd
  · obtain ⟨n, hn⟩ := missing
    rw [hd] at hn
    contradiction

theorem binary_admitted : Transfer binary := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro n
    unfold binary
    split <;> split <;> omega
  · intro p hp h _ _
    apply (cross_iff_one hp).mpr
    unfold binary at h
    split at h <;> omega

theorem repeatable_admitted : Transfer repeatable := by
  refine ⟨rfl, rfl, fun _ => Nat.le_refl 1, ?_⟩
  intro p _ _ hz
  contradiction

theorem classification : Transfer d ↔ d = binary ∨ d = repeatable := by
  constructor
  · exact dichotomy
  · rintro (rfl | rfl)
    · exact binary_admitted
    · exact repeatable_admitted

end R2D.Addendum238.TransferCount
