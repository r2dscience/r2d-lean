/-
R²D • Two admitted cuts at each replacement
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import ReturnPeriod

namespace R2D.TwoCuts
open R2D.ReturnPeriod

variable {α β : Type} {r : Nat → α} {v : Nat → β} {b B k : Nat}

/-- Equality of the lower record must suffice to recover the upper
    report at a complete group or one position into the next.
    The offset is not additional input to the receiver. -/
def Reads (b : Nat) (r : Nat → α) (v : Nat → β) : Prop :=
  ∀ i j e f, e < 2 → f < 2 →
    r (b*i+e) = r (b*j+f) → v i = v j

/-- k nested comparisons. State types may differ at each level. -/
inductive Tower (b : Nat) : {α : Type} → Nat → (Nat → α) → Prop where
  | top {α : Type} {v : Nat → α} : v 0 ≠ v 1 → Tower b 0 v
  | level {α β : Type} {r : Nat → α} {v : Nat → β} {k : Nat} :
      Stable r → Reads b r v → Tower b k v → Tower b (k+1) r

/-- Read out the lower positions whose k base-b digits are all 0 or 1.
    Binary order enumerates them. -/
def pos (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, i => b * pos b k (i / 2) + i % 2

theorem zero_pos (b k : Nat) : pos b k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pos,ih]

theorem half_lt {i : Nat} (h : i < 2^(k+1)) : i / 2 < 2^k := by
  rw [Nat.pow_succ] at h
  omega

theorem pos_lt (hb : 2 ≤ b) (k i : Nat) : pos b k i < b^k := by
  induction k generalizing i with
  | zero => simp [pos]
  | succ k ih =>
    have g := Nat.mul_le_mul_left b (show pos b k (i/2)+1 ≤ b^k from ih _)
    rw [Nat.mul_add, Nat.mul_one] at g
    rw [pos, Nat.pow_succ, Nat.mul_comm (b^k)]
    omega

theorem adjacent_freezes (s : Stable r) {p n : Nat}
    (e : r p = r (p+1)) (h : p ≤ n) : r p = r n := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  have j := multiples (d:=1) s e (Nat.le_refl p) z
  simpa using j

theorem full (g : Reads b r v) {x y : Nat}
    (h : r (b*x) = r (b*y)) : v x = v y := g x y 0 0 (by decide) (by decide) h

theorem inside (t : Tower b k r) (i : Nat) : r (pos b k i) ≠ r (b^k) := by
  induction t generalizing i with
  | top h => simpa [pos] using h
  | @level α β r v k s g u ih =>
    rw [pos,Nat.pow_succ,Nat.mul_comm (b^k)]
    intro h
    exact ih (i/2) (g _ _ (i%2) 0 (by omega) (by decide) h)

theorem two_offsets (s : Stable r) {x y : Nat} (h : x < y) (e : r x ≠ r y)
    {i j : Nat} (hi : i < 2) (hj : j < 2)
    (q : r (x+i) = r (x+j)) : i=j := by
  have t : r x ≠ r (x+1) := fun k => e (adjacent_freezes s k (by omega))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp_all

theorem distinct (hb : 2 ≤ b) (t : Tower b k r) :
    ∀ i j, i < 2^k → j < 2^k → r (pos b k i) = r (pos b k j) → i = j := by
  induction t with
  | top _ => intro i j hi hj _; simp at hi hj; omega
  | @level α β r v k s g u ih =>
    intro i j hi hj h
    simp only [pos] at h
    have m := g (pos b k (i/2)) (pos b k (j/2)) (i%2) (j%2)
      (by omega) (by omega) h
    have e : i/2=j/2 := ih _ _ (half_lt hi) (half_lt hj) m
    rw [← e] at h
    have tt : b * pos b k (i/2) < b * b^k :=
      Nat.mul_lt_mul_of_pos_left (pos_lt hb _ _) (by omega)
    have u0 : r (b * pos b k (i/2)) ≠ r (b * b^k) :=
      fun eq => inside u (i/2) (full g eq)
    have off := two_offsets s tt u0 (by omega) (by omega) h
    omega

theorem capacity (hb : 2 ≤ b) (t : Tower b k r) :
    ∃ f : Nat → Nat, ∀ i j, i < 2^k+1 → j < 2^k+1 → r (f i)=r (f j) → i=j := by
  refine ⟨fun i => if i < 2^k then pos b k i else b^k, ?_⟩
  intro i j hi hj e
  by_cases h : i < 2^k
  · by_cases g : j < 2^k
    · simp only [if_pos h,if_pos g] at e
      exact distinct hb t i j h g e
    · simp only [if_pos h,if_neg g] at e
      exact False.elim (inside t i e)
  · by_cases g : j < 2^k
    · simp only [if_neg h,if_pos g] at e
      exact False.elim (inside t j e.symm)
    · omega

theorem self_tower (s : Stable r) (g : Reads b r r) (h : r 0 ≠ r 1)
    (k : Nat) : Tower b k r := by
  induction k with
  | zero => exact .top h
  | succ k ih => exact .level s g ih

theorem whole_only (i j : Nat) (e : (3*i)%2=(3*j)%2) : i%2=j%2 := by omega

theorem partial_fails : ¬ Reads 3 (fun i => i%2) (fun i => i%2) := by
  intro h
  have a := h 0 1 1 0 (by decide) (by decide) (by decide)
  contradiction

theorem nine_example :
    [pos 3 2 0,pos 3 2 1,pos 3 2 2,pos 3 2 3,3^2]=[0,1,3,4,9] := by decide

end R2D.TwoCuts
