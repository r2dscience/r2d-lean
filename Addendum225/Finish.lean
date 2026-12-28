/-
R²D • Sharp cost of a first completion at selected cuts
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import TwoCuts
namespace R2D.Finish
open R2D.ReturnPeriod R2D.TwoCuts
variable {α : Type} {r : Nat → α} {M B i j b k : Nat}

/-- M is a required position before the first complete B-group.
    At the same offset after any positive number of B-groups the
    retained answer must distinguish that a group has been completed. -/
def Remembers (r : Nat → α) (B M : Nat) :=
  ∀ d : Nat, 0 < d → r M ≠ r (M+B*d)

/-- A collision with the earlier position no later than M would
    repeat an answer across the first completion. -/
theorem no_early_repeat (s : Stable r) (h : Remembers r B M)
    (hi : i ≤ M) (lt : i < j) : r i ≠ r j := by
  intro e
  have g : r i = r (i+(j-i)) := by rwa [show i+(j-i)=j by omega]
  have u := multiples s g hi B
  rw [Nat.mul_comm (j-i) B] at u
  exact h (j-i) (by omega) u

theorem prefix_cost (s : Stable r) (h : Remembers r B M)
    (hi : i ≤ M+1) (hj : j ≤ M+1) (e : r i = r j) : i=j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (no_early_repeat s h (by omega) lt e)
  · exact eq
  · exact False.elim (no_early_repeat s h (by omega) gt e.symm)

/-- Every adequate stable reading refines the saturated record. -/
theorem necessary (s : Stable r) (h : Remembers r B M)
    (e : r i=r j) : min i (M+1) = min j (M+1) := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · by_cases p : i ≤ M
    · exact False.elim (no_early_repeat s h p lt e)
    · omega
  · rw [eq]
  · by_cases p : j ≤ M
    · exact False.elim (no_early_repeat s h p gt e.symm)
    · omega

def cap (M n : Nat) := min n (M+1)

theorem stable_cap (M : Nat) : Stable (cap M) := by
  intro i j e t
  unfold cap at *
  omega

theorem cap_value {e : Nat} (h : M < B) (he : e ≤ M) (n : Nat) :
    cap M (e+B*n) = M+1 ↔ 0 < n := by
  unfold cap
  by_cases u : n=0
  · rw [u,Nat.mul_zero]; omega
  · have g : B ≤ B*n := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left B (show 1 ≤ n by omega)
    omega

theorem cap_remembers (h : M < B) : Remembers (cap M) B M := by
  intro d hd eq
  have g := (cap_value h (Nat.le_refl M) d).mpr hd
  rw [←eq] at g
  unfold cap at g
  omega

/-- At every admitted offset through M, the upper question is whether
    any B-group has completed. The receiver is not given the offset. -/
def Enough (r : Nat → α) (B M : Nat) :=
  ∀ x y n m, x ≤ M → y ≤ M → r (x+B*n)=r (y+B*m) → (0<n ↔ 0<m)

theorem enough_remembers (g : Enough r B M) : Remembers r B M := by
  intro d hd e
  have t := g M M 0 d (Nat.le_refl _) (Nat.le_refl _) (by simpa using e)
  omega

theorem sharp (s : Stable r) (h : M < B) :
    Enough r B M ↔ ∀ i j, r i=r j → cap M i=cap M j := by
  constructor
  · exact fun g _ _ e => necessary s (enough_remembers g) e
  · intro f x y n m hx hy e
    exact (cap_value h hx n).symm.trans
      ((iff_of_eq (congrArg (fun z => z = M+1) (f _ _ e))).trans (cap_value h hy m))

theorem cap_enough (h : M < B) : Enough (cap M) B M :=
  (sharp (stable_cap M) h).mpr (fun _ _ e => e)

/-- When only offsets zero and one are admitted, the maximum possible
    unfinished offset satisfies span b (k+1) = b * span b k + 1. -/
def span (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => b * span b k + 1

theorem span_lt (hb : 2 ≤ b) (k : Nat) : span b k < b^k := by
  induction k with
  | zero => simp [span]
  | succ k ih =>
    have g := Nat.mul_le_mul_left b (show span b k + 1 ≤ b^k from ih)
    rw [Nat.mul_add,Nat.mul_one] at g
    rw [span,Nat.pow_succ,Nat.mul_comm (b^k)]
    omega

/-- This tower asks the top record to distinguish zero completions
    from *every* positive number, even after the first one. -/
inductive Persistent (b : Nat) : {α : Type} → Nat → (Nat → α) → Prop where
  | top {α : Type} {v : Nat → α} :
      (∀ n, 0 < n → v 0 ≠ v n) → Persistent b 0 v
  | level {α β : Type} {r : Nat → α} {v : Nat → β} {k : Nat} :
      Stable r → Reads b r v → Persistent b k v → Persistent b (k+1) r

theorem remembers_span (t : Persistent b k r) :
    Remembers r (b^k) (span b k) := by
  induction t with
  | top u =>
    intro d hd
    simpa [span] using u d hd
  | @level α β r v k _ g u ih =>
    intro d hd h
    apply ih d hd
    apply g _ _ 1 1 (by decide) (by decide)
    rw [span, Nat.pow_succ] at h
    rw [Nat.mul_add, ←Nat.mul_assoc, Nat.mul_comm b (b^k)]
    rw [Nat.add_right_comm (b*span b k) 1] at h
    exact h

theorem lower_bound (s : Stable r) (t : Persistent b k r)
    (e : r i=r j) : cap (span b k) i=cap (span b k) j :=
  necessary s (remembers_span t) e

theorem grouped_cap (hb : 2 ≤ b) (M : Nat) :
    Reads b (cap (b*M+1)) (cap M) := by
  intro i j e f he hf h
  unfold cap at h ⊢
  have g (x y : Nat) (lt : x < y) (hx : x ≤ M)
      (p q : Nat) (hp : p < 2) :
      min (b*x+p) (b*M+1+1) < min (b*y+q) (b*M+1+1) := by
    have t := Nat.mul_le_mul_left b (show x+1 ≤ y from lt)
    rw [Nat.mul_add, Nat.mul_one] at t
    have w := Nat.mul_le_mul_left b hx
    omega
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · by_cases a : i ≤ M
    · have := g _ _ lt a e f he
      omega
    · omega
  · rw [eq]
  · by_cases a : j ≤ M
    · have := g _ _ gt a f e hf
      omega
    · omega

theorem attained (hb : 2 ≤ b) (k : Nat) :
    Persistent b k (cap (span b k)) := by
  induction k with
  | zero =>
    apply Persistent.top
    intro n hn
    simp only [span,cap]
    omega
  | succ k ih => exact .level (stable_cap _) (grouped_cap hb _) ih

theorem three_twice : span 3 2=4 ∧ 3^2=9 ∧
    Persistent 3 2 (cap 4) ∧ cap 4 4 ≠ cap 4 5 ∧ cap 4 5=cap 4 9 :=
  ⟨rfl,rfl,attained (b:=3) (by decide) 2,by decide,by decide⟩

end R2D.Finish
