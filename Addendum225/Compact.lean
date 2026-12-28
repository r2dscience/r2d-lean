/-
R²D • A stable count distinguishes its earliest returns first
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import ReturnPeriod

/-!
If a stable answer distinguishes K possibly scattered counts, then
it already distinguishes 0 through K−1. No assumption that the entire
set of answers is finite, or that the count increases the label, is used.
-/
namespace R2D.Compact
open R2D.ReturnPeriod

/-- An elementary finite pigeonhole bound, with explicit index ranges. -/
theorem range_bound {K M : Nat} (g : Nat → Nat)
    (bound : ∀ i, i < K → g i < M)
    (sep : ∀ i j, i < K → j < K → g i = g j → i = j) :
    K ≤ M := by
  induction M generalizing K g with
  | zero =>
    by_cases h : 0 < K
    · have := bound 0 h
      omega
    · omega
  | succ m ih =>
    cases K with
    | zero => omega
    | succ k =>
      -- Delete the last input. Its former output is now available to
      -- replace m on the remaining inputs whenever that is needed.
      let h (i : Nat) := if g i = m then g k else g i
      have free (i : Nat) (hi : i < k) : g i ≠ g k := by
        intro e
        have := sep i k (by omega) (by omega) e
        omega
      have small (i : Nat) (hi : i < k) : h i < m := by
        have := free i hi
        have u := bound i (by omega)
        have v := bound k (by omega)
        unfold h
        split <;> omega
      have keep (i j : Nat) (hi : i < k) (hj : j < k) (e : h i = h j) :
          i = j := by
        apply sep i j (by omega) (by omega)
        have x := free i hi
        have y := free j hj
        unfold h at e
        split at e <;> split at e <;> omega
      exact Nat.succ_le_succ (ih h small keep)

variable {α : Type} {r : Nat → α} {K i j : Nat}

/-- The base i is the start of a repeat and j is its next known visit.
    This period need not be the least one. -/
def index (i j n : Nat) : Nat :=
  if n < i then n else i+(n-i)%(j-i)

theorem index_lt (lt : i < j) (n : Nat) : index i j n < j := by
  have := Nat.mod_lt (n-i) (show 0 < j-i by omega)
  unfold index
  split <;> omega

theorem index_keeps (s : Stable r) (lt : i < j) (e : r i = r j) (n : Nat) :
    r (index i j n) = r n := by
  unfold index
  split
  · rfl
  · have step : r i = r (i+(j-i)) := by
      rwa [show i+(j-i)=j by omega]
    have h := reduce_offset s step (n-i)
    rw [show i+(n-i)=n by omega] at h
    exact h.symm

/-- After a collision at i < j every answer has a representative
    strictly below j, so a family of K distinct answers has K ≤ j. -/
theorem collision_bound (s : Stable r) (lt : i < j) (e : r i = r j)
    (w : ∃ f : Nat → Nat, ∀ a b, a < K → b < K → r (f a) = r (f b) → a = b) :
    K ≤ j := by
  obtain ⟨f,sep⟩ := w
  apply range_bound (fun a => index i j (f a)) (fun a _ => index_lt lt _)
  intro a b ha hb h
  apply sep a b ha hb
  exact (index_keeps s lt e (f a)).symm.trans
    ((congrArg r h).trans (index_keeps s lt e (f b)))

theorem prefix_exact (s : Stable r)
    (w : ∃ f : Nat → Nat, ∀ i j, i < K → j < K → r (f i) = r (f j) → i = j) :
    ∀ i j, i < K → j < K → r i = r j → i = j := by
  intro a b ha hb e
  rcases Nat.lt_trichotomy a b with lt|eq|gt
  · have := collision_bound s lt e w
    omega
  · exact eq
  · have := collision_bound s gt e.symm w
    omega

end R2D.Compact
