/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
The three-mode return table.

A state v has occupancy (p,1,0). X transfers from the first mode to the
second, Y from the second to the third. The lower-case maps reverse them.
A single ambient additive space can contain all of the occupancy spaces.

The transfer relations are assumptions at the four indicated inputs.
The proofs use only addition, zero and the action of natural numbers by
repeated addition. They neither identify physical modes nor assume that
the target of the two routes has dimension one.
-/
namespace R2D.Addendum238.Returns

universe u

/-- Only the additive monoid structure of the ambient space is needed. -/
class Space (V : Type u) extends Zero V, Add V where
  zero_add : ∀ a : V, 0 + a = a
  add_zero : ∀ a : V, a + 0 = a
  add_assoc : ∀ a b c : V, (a + b) + c = a + (b + c)

variable {V : Type u} [Space V]

def copies : Nat → V → V
  | 0, _ => 0
  | n+1, v => copies n v + v

theorem one_copy (v : V) : copies 1 v = v := Space.zero_add v

theorem add_copies (m n : Nat) (v : V) :
    copies (m+n) v = copies m v + copies n v := by
  induction n with
  | zero => exact (Space.add_zero _).symm
  | succ n ih =>
    rw [Nat.add_succ, copies, ih, Space.add_assoc]
    rfl

theorem mul_copies (m n : Nat) (v : V) :
    copies m (copies n v) = copies (m*n) v := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [copies, ih, Nat.succ_mul, add_copies]

structure Additive (F : V → V) : Prop where
  map_zero : F 0 = 0
  map_add : ∀ a b, F (a + b) = F a + F b

theorem Additive.map_copies {F : V → V} (h : Additive F) (n : Nat) (v : V) :
    F (copies n v) = copies n (F v) := by
  induction n with
  | zero => exact h.map_zero
  | succ n ih => rw [copies, h.map_add, ih, copies]

/-- The difference between source and destination occupancies is k ≥ 0. -/
def Balance (F R : V → V) (k : Nat) (z : V) : Prop :=
  R (F z) = F (R z) + copies k z

theorem reverse_forward {F R : V → V} {k : Nat} {z : V}
    (h : Balance F R k z) (a : Additive F) (hz : R z = 0) :
    R (F z) = copies k z := by
  unfold Balance at h
  rw [hz, a.map_zero, Space.zero_add] at h
  exact h

/-- Cancellation of the integer action on the isolated mode is an input.
For example, multiplication by k > 0 is injective on a complex vector space. -/
theorem isolated_injection {F R : V → V} {k : Nat} {u v : V}
    (a : Additive F) (hu : Balance F R k u) (hv : Balance F R k v)
    (zu : R u = 0) (zv : R v = 0)
    (cancel : ∀ u v : V, copies k u = copies k v → u = v)
    (same : F u = F v) : u = v := by
  apply cancel
  rw [← reverse_forward hu a zu, ← reverse_forward hv a zv, same]

/-- The two orders of transfer both end at occupancy (p−1,1,1). -/
structure Table (p : Nat) (X Y x y : V → V) (v : V) : Prop where
  xy_YX : x (y (Y (X v))) = copies (2*(p-1)) v
  xy_XY : x (y (X (Y v))) = copies (p-1) v
  yx_YX : y (x (Y (X v))) = copies (p-1) v
  yx_XY : y (x (X (Y v))) = copies p v

/-- Compute all four returns from the reduced reverse identities. -/
theorem four_returns {p : Nat} {X Y x y : V → V} {v : V}
    (aY : Additive Y) (ax : Additive x) (ay : Additive y)
    (xx : x (X v) = copies (p-1) v) (yy : y (Y v) = v)
    (yyX : y (Y (X v)) = copies 2 (X v))
    (xxY : x (X (Y v)) = copies p (Y v))
    (xY : x (Y (X v)) = Y (x (X v))) (yX : y (X (Y v)) = X (y (Y v))) :
    Table p X Y x y v := by
  constructor
  · rw [yyX, ax.map_copies, xx, mul_copies]
  · rw [yX, yy, xx]
  · rw [xY, xx, aY.map_copies, ay.map_copies, yy]
  · rw [xxY, ay.map_copies, yy]

/-- Local hypotheses at the last occupied level. The mixed commutations
are required only at v and the specified once-transferred states. -/
structure Relations (p : Nat) (X Y x y : V → V) (v : V) : Prop where
  positive : 0 < p
  addX : Additive X
  addY : Additive Y
  addx : Additive x
  addy : Additive y
  blocked : x v = 0
  empty : y v = 0
  atX : Balance X x (p-1) v
  atY : Balance Y y 1 v
  afterX : Balance Y y 2 (X v)
  afterY : Balance X x p (Y v)
  commuteX : x (Y v) = Y (x v)
  commuteY : y (X v) = X (y v)
  commuteX_afterX : x (Y (X v)) = Y (x (X v))
  commuteY_afterY : y (X (Y v)) = X (y (Y v))

/-- Derive the reduced identities and hence the full return table. -/
theorem return_table {p : Nat} {X Y x y : V → V} {v : V}
    (h : Relations p X Y x y v) : Table p X Y x y v := by
  have xY : x (Y v) = 0 := by rw [h.commuteX, h.blocked, h.addY.map_zero]
  have yX : y (X v) = 0 := by rw [h.commuteY, h.empty, h.addX.map_zero]
  exact four_returns h.addY h.addx h.addy
    (reverse_forward h.atX h.addX h.blocked)
    ((reverse_forward h.atY h.addY h.empty).trans (one_copy v))
    (reverse_forward h.afterX h.addY yX)
    (reverse_forward h.afterY h.addX xY)
    h.commuteX_afterX h.commuteY_afterY

end R2D.Addendum238.Returns
