/-
R²D • A partial group and the reference comparison
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Compact
import TwoCuts
import Mirror

namespace R2D.Resolution
open R2D.ReturnPeriod R2D.TwoCuts

variable {α : Type} {r : Nat → α} {b k n m : Nat}

/-- A nontrivial distinction can be lifted to a whole prefix. -/
theorem initial_exact (s : Stable r) (hb : 2 ≤ b) (t : Tower b k r)
    (hn : n ≤ 2^k) (hm : m ≤ 2^k) (e : r n = r m) : n=m :=
  Compact.prefix_exact s (capacity hb t) n m (by omega) (by omega) e

theorem growth (n : Nat) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem every_depth (s : Stable r) (hb : 2 ≤ b) (t : ∀ j, Tower b j r)
    (e : r n = r m) : n=m := by
  have g := growth (n+m)
  exact initial_exact s hb (t (n+m)) (by omega) (by omega) e

theorem collapse (s : Stable r) (e : r 0 = r 1) (i : Nat) : r i = r 0 :=
  (adjacent_freezes (p:=0) s e (Nat.zero_le i)).symm

/-- Self-comparison here means the *same* equality rule for counts in
    two units. The argument does not impose this across all boundaries. -/
theorem dichotomy (s : Stable r) (hb : 2 ≤ b) (g : Reads b r r) :
    (∀ i, r i = r 0) ∨ (∀ i j, r i = r j → i=j) := by
  by_cases h : r 0 = r 1
  · exact Or.inl (collapse s h)
  · exact Or.inr (fun i j => every_depth s hb (self_tower s g h))

theorem from_one_two (s : Stable r) (hb : 2 ≤ b) (g : Reads b r r)
    (diff : r 1 ≠ r 2) (e : r n = r m) : n=m := by
  rcases dichotomy s hb g with f|f
  · exact False.elim (diff ((f 1).trans (f 2).symm))
  · exact f n m e

def diagonal (C : Nat → Nat → α) := fun n => C n n

variable {C : Nat → Nat → α} {a d e f : Nat}

/-- Use only the two balanced counts actually compared. -/
theorem finite_exchange (s : Stable (diagonal C)) (hb : 2 ≤ b)
    (t : Tower b k (diagonal C))
    (p : Mirror.Keeps a d e f C) (swap : Mirror.Symmetric C)
    (l : d*f ≤ 2^k) (u : a*e ≤ 2^k) : Mirror.Reciprocal a d e f := by

  exact Mirror.finite_test (p (Mirror.first_change a d e f)) (swap _ _)
    (p (Mirror.second_change a d e f)) (initial_exact s hb t l u)

theorem self_exchange (s : Stable (diagonal C)) (hb : 2 ≤ b)
    (g : Reads b (diagonal C) (diagonal C)) (diff : C 1 1 ≠ C 2 2)
    (h : Mirror.Positive a d e f) (p : Mirror.Keeps a d e f C)
    (swap : Mirror.Symmetric C) : Mirror.Reciprocal a d e f :=
  Mirror.reciprocal_of_test h p swap
    (fun _ _ e0 => from_one_two s hb g diff e0)

/-- Truncation distinguishes one balanced return from *all* larger
    counts, and is stable, yet admits a nonreciprocal change. -/
def cap (p q : Nat) := min 2 (p*q)

theorem cap_diagonal (n : Nat) : diagonal cap n = min 2 n := by
  change min 2 (n*n) = _
  by_cases h : 2 ≤ n
  · have g := Nat.mul_le_mul h h
    omega
  · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> decide

theorem cap_stable : Stable (diagonal cap) := by
  intro i j e t
  simp only [cap_diagonal] at e ⊢
  omega

theorem cap_separates {i : Nat} (hi : 2 ≤ i) : cap 1 1 ≠ cap i i := by
  change diagonal cap 1 ≠ diagonal cap i
  simp only [cap_diagonal]
  omega

theorem cap_swap : Mirror.Symmetric cap := by
  intro i j
  unfold cap
  rw [Nat.mul_comm i j]

theorem cap_change : Mirror.Keeps 2 3 1 1 cap := by
  intro p q u v h
  have eq := Mirror.product_cleared h
  unfold cap
  omega

theorem cap_example : ¬ Mirror.Reciprocal 2 3 1 1 ∧
    cap 1 1 ≠ cap 2 2 ∧ cap 2 2 = cap 3 3 := by
  unfold Mirror.Reciprocal cap
  decide

theorem cap_no_grouping (hb : 2 ≤ b) :
    ¬ Reads b (diagonal cap) (diagonal cap) := by
  intro g
  have t := from_one_two (n:=2) (m:=3) cap_stable hb g
    (cap_separates (by decide)) (by decide)
  contradiction

end R2D.Resolution
