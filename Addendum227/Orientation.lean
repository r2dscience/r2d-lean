/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D227

structure Report where
  t : Int
  x : Int
  y : Int
  z : Int

def backward (p : Report) : Report := ⟨-p.t,-p.x,-p.y,-p.z⟩
def agreement (p q : Report) := p.t*q.t + p.x*q.x + p.y*q.y + p.z*q.z
def interval (p : Report) := p.t*p.t - (p.x*p.x+p.y*p.y+p.z*p.z)

theorem interval_symmetric (p : Report) : interval (backward p) = interval p := by
  simp [interval, backward, Int.neg_mul_neg]

theorem reverse_both (p q : Report) :
    agreement (backward p) (backward q) = agreement p q := by
  simp [agreement, backward, Int.neg_mul_neg]

theorem reverse_one (p q : Report) :
    agreement (backward p) q = -agreement p q := by
  simp only [agreement, backward, Int.neg_mul]
  omega

theorem orientation_exclusive (p q : Report) (h : 0 < agreement p q) :
    agreement (backward p) q < 0 := by
  rw [reverse_one]
  omega

/-- The ratio is assigned to a specified segment, independently of its order. -/
def Pass (H L a b : Nat) := L*b = H*a

theorem strict_pass {H L a b : Nat} (ha : 0 < a) (hl : L < H) (h : Pass H L a b) :
    a < b := by
  have ht := Nat.mul_lt_mul_of_pos_right hl ha
  unfold Pass at h
  rw [← h] at ht
  exact Nat.lt_of_mul_lt_mul_left ht

theorem at_most_one {H L a b : Nat} (ha : 0 < a) (hl : L < H)
    (h : Pass H L a b) : ¬ Pass H L b a := by
  have e := strict_pass ha hl h
  exact fun r => Nat.lt_asymm e (strict_pass (by omega) hl r)

theorem reciprocal {a b l : Nat} (hl : 0 < l) : Pass l l a b ↔ b = a :=
  ⟨Nat.mul_left_cancel hl, fun e => by simp [Pass,e]⟩

theorem never_decreases {H L a b : Nat} (hp : 0 < L) (hl : L ≤ H)
    (h : Pass H L a b) : a ≤ b := by
  apply Nat.le_of_mul_le_mul_left _ hp
  exact h.symm ▸ Nat.mul_le_mul_right a hl

theorem compose {h l u v a b c : Nat} (e : Pass h l a b) (f : Pass u v b c) :
    Pass (h*u) (l*v) a c := by
  unfold Pass at *
  calc
    l*v*c = l*(v*c) := Nat.mul_assoc .. 
    _ = u*(l*b) := by rw [f]; ac_rfl
    _ = h*u*a := by rw [e]; ac_rfl

/-- A nondecreasing background can return only along reciprocal steps. -/
theorem constant_between {b : Nat → Nat} (mono : ∀ i j, i ≤ j → b i ≤ b j)
    {n i : Nat} (ret : b n = b 0) (hi : i ≤ n) : b i = b 0 := by
  have h := mono i n hi
  have g := mono 0 i (Nat.zero_le i)
  omega

theorem equal_legs_of_return {H L a : Nat} (ha : a > 0) (h : Pass H L a a) :
    L = H := Nat.mul_right_cancel ha h

theorem segment_example : Pass 3 2 2 3 ∧ Pass 4 3 3 4 ∧ Pass 2 1 1 2 ∧
    ¬ (∃ x, Pass 3 2 x 2) := by
  unfold Pass
  omega

/-- Reverse a proposed chronology. Each strict segment consumes at least one
whole unit. The finite bound is independent of how the reciprocal steps occur. -/
def drops (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => drops b n + (if b (n+1) < b n then 1 else 0)

theorem decrease_budget (b : Nat → Nat) (h : ∀ n, b (n+1) ≤ b n) (m : Nat) :
    b m + drops b m ≤ b 0 := by
  induction m with
  | zero => simp [drops]
  | succ m ih =>
    have g := h m
    rw [drops]
    split <;> omega

theorem finite_bound (b : Nat → Nat) (p : ∀ i, 0 < b i) (h : ∀ n, b (n+1) ≤ b n)
    (m : Nat) : drops b m < b 0 := by
  have := decrease_budget b h m
  have := p m
  omega

theorem marked_end (b : Nat → Nat) (p : ∀ i, 0 < b i)
    (many : ∀ k, ∃ m, k ≤ drops b m) : ¬ ∀ n, b (n+1) ≤ b n := by
  intro h
  obtain ⟨m, hm⟩ := many (b 0)
  exact Nat.not_lt_of_ge hm (finite_bound b p h m)

end R2D227
