/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
A transfer on a word is the sum of readings after one eligible entry
has changed. Testing on an arbitrary integer reading includes the indicator
of any output word. Thus the identities hold coefficient by coefficient on
formal words. The first argument of a nested sum is the first change made.
-/
namespace R2D.Addendum238.Words

variable {M : Type} [DecidableEq M]


def count (i : M) : List M → Int
  | [] => 0
  | j :: w => (if j = i then 1 else 0) + count i w

def act (i j : M) (f : List M → Int) : List M → Int
  | [] => 0
  | k :: w => (if k = i then f (j :: w) else 0) + act i j (fun zs => f (k :: zs)) w

theorem add (i j : M) (w : List M) (f g : List M → Int) :
    act i j (fun t => f t + g t) w = act i j f w + act i j g w := by
  induction w generalizing f g with
  | nil => simp [act]
  | cons k w ih =>
    have h := ih (fun zs => f (k :: zs)) (fun zs => g (k :: zs))
    simp only [act] at h ⊢
    split <;> omega

theorem zero (i j : M) (w : List M) : act i j (fun _ => 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons k w ih => simp [act, ih]

theorem split_two (a b c d i : M) (w : List M) (f : List M → Int) :
    act a b (act c d f) (i :: w) =
      (if i = a then (if b = c then f (d :: w) else 0) else 0)
      + (if i = a then act c d (fun zs => f (b :: zs)) w else 0)
      + (if i = c then act a b (fun zs => f (d :: zs)) w else 0)
      + act a b (act c d (fun zs => f (i :: zs))) w := by
  have h : (fun zs => act c d f (i :: zs)) =
      fun t => (if i = c then f (d :: t) else 0) + act c d (fun zs => f (i :: zs)) t := by
    funext t
    rfl
  rw [act, act, h, add]
  by_cases hi : i = c
  · simp only [hi, if_true]
    split <;> omega
  · simp only [hi, if_false, zero]
    split <;> omega

theorem disjoint_ends (a b c d : M) (h : b ≠ c) (k : d ≠ a) (w : List M)
    (f : List M → Int) :
    act a b (act c d f) w = act c d (act a b f) w := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [split_two, split_two, ih (fun zs => f (i :: zs))]
    simp only [h,k,if_false,ite_self]
    omega

theorem reverse_difference (a b : M) (w : List M) (f : List M → Int) :
    act a b (act b a f) w - act b a (act a b f) w =
       (count a w - count b w) * f w := by
  induction w generalizing f with
  | nil => simp [act,count]
  | cons i w ih =>
    have h := ih (fun zs => f (i :: zs))
    rw [split_two, split_two, count, count]
    have ap : (if i = a then f (a :: w) else 0) = (if i = a then (1:Int) else 0) * f (i :: w) := by
      by_cases e : i = a <;> simp [e]
    have bp : (if i = b then f (b :: w) else 0) = (if i = b then (1:Int) else 0) * f (i :: w) := by
      by_cases e : i = b <;> simp [e]
    simp only [if_true, ap, bp, Int.sub_mul, Int.add_mul] at h ⊢
    omega

/- In (238.2) the first bit indexes a member of a two-word catalogue.
The parameter same selects repetition or its exclusion. -/
def pair (same i : Bool) : Bool × Bool := (i, if same then i else !i)

def occurrence (a b : Bool) : Nat := if a = b then 1 else 0

/-- Either catalogue gives exactly one copy of each label in each
position. Complementing both labels interchanges its two members.
A word has equal entries precisely in the first catalogue. -/
theorem catalogues (same i a : Bool) :
    occurrence (pair same false).1 a + occurrence (pair same true).1 a = 1 ∧
    occurrence (pair same false).2 a + occurrence (pair same true).2 a = 1 ∧
    (!(pair same i).1, !(pair same i).2) = pair same (!i) ∧
    ((pair same i).1 = (pair same i).2 ↔ same = true) := by
  cases same <;> cases i <;> cases a <;> decide

end R2D.Addendum238.Words
