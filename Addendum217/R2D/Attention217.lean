/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.

Addendum 217. A change of coordinates inside a dot-product attention head.
Query and key vectors are columns. Matrix entries are indexed by row, then column.
The argument concerns exact arithmetic at the point of comparison.
-/
import Std

namespace R2D.Addendum217
namespace Attention

/-- Only these scalar laws are needed for the finite matrix argument. -/
class ScalarLaws (R : Type) [Zero R] [Add R] [Mul R] : Prop where
  add_zero : ∀ a : R, a + 0 = a
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  mul_zero : ∀ a : R, a * 0 = 0
  mul_add : ∀ a b c : R, a * (b + c) = a*b + a*c
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)

instance intScalarLaws : ScalarLaws Int where
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  mul_zero := Int.mul_zero
  mul_add := Int.mul_add
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc

section Matrices
variable {R : Type} [Zero R] [Add R]
variable {I J : Type} {n : Nat}

private def total (is : List I) (f : I → R) : R := (is.map f).sum
private theorem total_cons (i : I) (is : List I) (f : I → R) :
    total (i :: is) f = f i + total is f := by
  simp [total]
private theorem total_nil (f : I → R) : total [] f = 0 := by
  simp [total]

variable [Mul R]

/-- The dot product in a finite coordinate system. -/
def dot (v w : Fin n → R) : R :=
  total (List.finRange n) (fun i => v i * w i)

/-- A matrix acting on a column vector. -/
def act (M : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) : R :=
  dot (M i) v

def transpose (M : Fin n → Fin n → R) (i j : Fin n) : R := M j i

/-- The raw scores for arbitrary sets of query positions and key positions. -/
def scores (q : I → Fin n → R) (k : J → Fin n → R) (i : I) (j : J) : R :=
  dot (q i) (k j)

variable [ScalarLaws R]
open ScalarLaws

private theorem total_zero (is : List I) :
    total is (fun _ => (0 : R)) = 0 := by
  induction is with
  | nil => exact total_nil _
  | cons i is ih => rw [total_cons, ih, add_zero]

private theorem total_add (is : List I) (f g : I → R) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => rw [total_nil, total_nil, total_nil, add_zero]
  | cons i is ih =>
    rw [total_cons, total_cons, total_cons, ih, add_assoc, add_assoc,
        ← add_assoc (g i), add_comm (g i), add_assoc]

private theorem mul_total (r : R) (is : List I) (f : I → R) :
    r * total is f = total is (fun i => r * f i) := by
  induction is with
  | nil => rw [total_nil, total_nil, mul_zero]
  | cons i is ih => rw [total_cons, total_cons, mul_add, ih]

private theorem total_swap (is : List I) (js : List J) (f : I → J → R) :
    total is (fun i => total js (f i)) =
    total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil =>
    simp only [total_nil, total_zero]
  | cons i is ih =>
    simp only [total_cons, ih]
    exact (total_add js (f i) (fun j => total is (fun k => f k j))).symm

/-- Move a matrix across the pairing by exchanging the two finite sums. -/
theorem dot_transpose (N : Fin n → Fin n → R) (v k : Fin n → R) :
    dot v (act (transpose N) k) = dot (act N v) k := by
  unfold act dot transpose
  let s := List.finRange n
  calc
    _ = total s (fun i => total s (fun j => v i * (N j i * k j))) := by
      apply congrArg (total s)
      funext i
      exact mul_total _ _ _
    _ = total s (fun j => total s (fun i => v i * (N j i * k j))) :=
      total_swap s s (fun i j => v i * (N j i * k j))
    _ = _ := by
      apply congrArg (total s)
      funext j
      rw [mul_comm _ (k j), mul_total]
      apply congrArg (total s)
      funext i
      rw [← mul_assoc, mul_comm (v i), mul_comm _ (k j)]

/-- The inverse action is the only hypothesis about the two matrices. -/
theorem score_preserved (M N : Fin n → Fin n → R)
    (inv : ∀ v, act N (act M v) = v) (q k : Fin n → R) :
    dot (act M q) (act (transpose N) k) = dot q k := by
  rw [dot_transpose, inv]

theorem scores_preserved (M N : Fin n → Fin n → R)
    (inv : ∀ v, act N (act M v) = v)
    (q : I → Fin n → R) (k : J → Fin n → R) :
    scores (act M ∘ q) (act (transpose N) ∘ k) = scores q k := by
  funext i j
  exact score_preserved M N inv (q i) (k j)

/-- Any fixed function of the score table and the same values gives the same
output. This includes scaling and row softmax followed by value aggregation
when the scalar operations and the chosen output function implement them. -/
theorem output_preserved {V O : Type} (M N : Fin n → Fin n → R)
    (inv : ∀ v, act N (act M v) = v)
    (q : I → Fin n → R) (k : J → Fin n → R)
    (readout : (I → J → R) → V → O) (values : V) :
    readout (scores (act M ∘ q) (act (transpose N) ∘ k)) values =
      readout (scores q k) values := by
  rw [scores_preserved M N inv]

end Matrices

/- A concrete nonisometric example. A shear keeps all entries integral. -/
def vec (x y : Int) (i : Fin 2) : Int := if i = 0 then x else y
def shear (i : Fin 2) : Fin 2 → Int :=
  if i = 0 then vec 1 1 else vec 0 1
def undo (i : Fin 2) : Fin 2 → Int :=
  if i = 0 then vec 1 (-1) else vec 0 1

private theorem dot_two (x y : Fin 2 → Int) :
    dot x y = x 0 * y 0 + (x 1 * y 1 + 0) := by
  have h : List.finRange 2 = [0, 1] := by decide
  simp only [dot, h, total_cons, total_nil]

theorem shear_inverse (x : Fin 2 → Int) : act undo (act shear x) = x := by
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [act, dot_two, undo, shear, vec] <;> omega

theorem shear_scores {I J : Type} (q : I → Fin 2 → Int) (k : J → Fin 2 → Int) :
    scores (act shear ∘ q) (act (transpose undo) ∘ k) = scores q k :=
  scores_preserved _ _ shear_inverse q k

/-- The second basis vector changes squared length. The two queries
cease to be orthogonal, even though every query–key score survives. -/
theorem shear_geometry :
    let p := vec 1 0
    let q := vec 0 1
    dot q q = 1 ∧
    dot (act shear q) (act shear q) = 2 ∧
    dot p q = 0 ∧
    dot (act shear p) (act shear q) = 1 := by
  decide

end Attention
end R2D.Addendum217
