/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Decisions

/-!
Integer paths for the two stipulated eight-switch schedules. A step uses
the cross-multiplied equation, so every intermediate background is a
whole number. No empirical interpretation of the schedule is used.
-/
namespace R2D229.Eight
open Decisions

def Step (i b c : Nat) : Prop :=
  0 < i ∧ i < 8 ∧ 0 < b ∧ b < c ∧ b * ((i+1)*(9-i)) = c * (i*(8-i))

inductive Path : Nat → List Nat → Nat → Prop
  | nil (b : Nat) : Path b [] b
  | cons {b c d i : Nat} {is : List Nat} :
      Step i b c → Path c is d → Path b (i :: is) d

theorem join {b c d : Nat} {u v : List Nat}
    (p : Path b u c) (q : Path c v d) : Path b (u ++ v) d := by
  induction p with
  | nil => exact q
  | cons step _ ih => exact .cons step (ih q)

def A := [2, 1]
def B := [3, 4, 3]

theorem passage_A {t : Nat} (ht : 0 < t) : Path (20*t) A (80*t) := by
  refine .cons (c := 35*t) ?_ (.cons ?_ (.nil _)) <;> unfold Step <;> omega

theorem passage_B {t : Nat} (ht : 0 < t) : Path (20*t) B (80*t) := by
  refine .cons (c := 32*t) ?_ (.cons (c := 50*t) ?_ (.cons ?_ (.nil _))) <;>
    unfold Step <;> omega

def schedule : List Bool → List Nat
  | [] => []
  | x :: xs => (if x then B else A) ++ schedule xs

theorem schedule_path (u : List Bool) {t : Nat} (ht : 0 < t) :
    Path (20*t) (schedule u) (20*t * 4^u.length) := by
  induction u generalizing t with
  | nil => simp [schedule, Path.nil]
  | cons b u ih =>
    have head : Path (20*t) (if b then B else A) (20*(4*t)) := by
      rw [← Nat.mul_assoc]
      cases b
      · exact passage_A ht
      · exact passage_B ht
    have tail := ih (t := 4*t) (by omega)
    rw [schedule, List.length_cons, Nat.pow_succ]
    have e : 20*t*(4^u.length*4) = 20*(4*t)*4^u.length := by ac_rfl
    rw [e]
    exact join head tail

theorem schedule_length (u : List Bool) :
    (schedule u).length = tally 2 3 u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [schedule, A, B, ih, tally] <;> omega

theorem count_formula (u : List Bool) :
    (schedule u).length = 2*u.length + copies u := by
  rw [schedule_length, tally_formula (by decide : 2 ≤ 3)]
  omega

theorem exact_interval (m n : Nat) :
    (∃ u : List Bool, u.length = m ∧ (schedule u).length = n ∧
      Path 20 (schedule u) (20 * 4^m)) ↔ 2*m ≤ n ∧ n ≤ 3*m := by
  constructor
  · rintro ⟨u, len, nt, _⟩
    have := copies_bound u
    rw [count_formula] at nt
    omega
  · rintro ⟨lo, hi⟩
    have len := word_length (by omega : n-2*m ≤ m)
    refine ⟨word m (n-2*m), len, ?_, ?_⟩
    · rw [count_formula, len, word_copies]
      omega
    · have path := schedule_path (word m (n-2*m)) (by decide : 0 < 1)
      rwa [len, Nat.mul_one] at path

theorem boundary_identifies_length (m n : Nat) :
    20 * 4^m = 20 * 4^n ↔ m = n := by
  constructor
  · intro h
    have e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 20) h
    have h₁ := Nat.pow_lt_pow_iff_right (by decide : 1 < 4) (n := n) (m := m)
    have h₂ := Nat.pow_lt_pow_iff_right (by decide : 1 < 4) (n := m) (m := n)
    omega
  · exact fun h => by rw [h]

theorem step_unique {i b c d : Nat} (u : Step i b c) (v : Step i b d) : c = d := by
  obtain ⟨lo, hi, _, _, e⟩ := u
  have eq := e.symm.trans v.2.2.2.2
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos lo (by omega)) eq

theorem path_unique {is : List Nat} {b c d : Nat}
    (p : Path b is c) (q : Path b is d) : c = d := by
  induction p with
  | nil => cases q; rfl
  | cons step _ ih =>
    cases q with
    | cons other tail =>
      cases step_unique step other
      exact ih tail

-- The endpoint itself fixes the number of complete passages. The
-- intermediate values in Path need not be carried into the reading.
theorem interval_at_endpoint (m n : Nat) :
    (∃ u, (schedule u).length = n ∧ Path 20 (schedule u) (20 * 4^m)) ↔
      2*m ≤ n ∧ n ≤ 3*m := by
  rw [← exact_interval]
  constructor
  · rintro ⟨u, count, path⟩
    have alt := schedule_path u (by decide : 0 < 1)
    rw [Nat.mul_one] at alt
    have len := (boundary_identifies_length _ _).mp (path_unique alt path)
    exact ⟨u, len, count, path⟩
  · rintro ⟨u, _, count, path⟩
    exact ⟨u, count, path⟩

theorem four_places (K : Nat) :
    CanDecide 2 2 3 K ↔ 3 ≤ K := sharp_decision_bound (by decide : 2 < 3)

theorem four_place_backgrounds :
    20 * 4^2 = 320 ∧ 20 * 4^4 = 5120 := by decide

end R2D229.Eight
