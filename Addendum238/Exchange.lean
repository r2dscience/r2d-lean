/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Addendum 238. Exchange of two entries in a word.

A list records positions in a comparison. The response to replacing one
occurrence is the sum over all eligible positions. Repetition of the
source letter in the surrounding lists is allowed. The exchange law
requires both the vanishing of words containing a duplicate and the
preservation of zero by the summed replacement.
-/
namespace R2D.Addendum238.Exchange

universe u v

/-- A two-sided zero is sufficient when the sums are read in list order. -/
class Response (V : Type v) extends Zero V, Add V where
  zero_add : ∀ x : V, 0 + x = x
  add_zero : ∀ x : V, x + 0 = x

variable {A : Type u} [DecidableEq A] {V : Type v} [Response V]

/-- Sum the responses to changing precisely one occurrence of a to b.
The tail is read with the original first letter restored. -/
def transfer (a b : A) (f : List A → V) : List A → V
  | [] => 0
  | c :: w =>
    if c = a then f (b :: w) + transfer a b (fun t => f (c :: t)) w
    else transfer a b (fun t => f (c :: t)) w

/-- A repeated a is unavailable in every surrounding record. -/
def Excluded (a : A) (f : List A → V) : Prop :=
  ∀ P Q R : List A, f (P ++ a :: (Q ++ a :: R)) = 0

/-- The single-word null relation survives the summed change. -/
def PreservesZero (a b : A) (f : List A → V) : Prop :=
  ∀ w, f w = 0 → transfer a b f w = 0

/-- Any transfer defined on responses and fixing zero has this property. -/
theorem of_response_map (a b : A) (f : List A → V) (T : V → V)
    (zero : T 0 = 0) (acts : ∀ w, T (f w) = transfer a b f w) :
    PreservesZero a b f := by
  intro w h
  rw [← acts, h, zero]

/-- If all readings with the same suffix vanish, replacements in the
prefix contribute zero. Replacements in the suffix still have to be read. -/
theorem drop_prefix (a b : A) (f : List A → V) (P W : List A)
    (h : ∀ p, f (p ++ W) = 0) :
    transfer a b f (P ++ W) = transfer a b (fun t => f (P ++ t)) W := by
  induction P generalizing f with
  | nil => rfl
  | cons c P ih =>
    have tail := ih (fun t => f (c :: t)) (fun p => h (c :: p))
    rw [List.cons_append, transfer]
    split
    · rw [show f (b :: (P ++ W)) = 0 from h (b :: P), Response.zero_add]
      exact tail
    · exact tail

/-- Every single replacement vanishes under an identically zero reading. -/
theorem transfer_zero (a b : A) (f : List A → V) (R : List A)
    (h : ∀ r, f r = 0) : transfer a b f R = 0 := by
  induction R generalizing f with
  | nil => rfl
  | cons c R ih =>
    have tail := ih (fun t => f (c :: t)) (fun r => h (c :: r))
    rw [transfer]
    split
    · rw [h, Response.zero_add]
      exact tail
    · exact tail

/-- Replacements in P, Q or R retain both designated copies of a.
Only replacements at the two chosen positions can contribute. -/
theorem two_positions (a b : A) (f : List A → V) (P Q R : List A)
    (h : Excluded a f) :
    transfer a b f (P ++ a :: (Q ++ a :: R)) =
      f (P ++ b :: (Q ++ a :: R)) + f (P ++ a :: (Q ++ b :: R)) := by
  rw [drop_prefix a b f P _ (fun p => h p Q R)]
  rw [transfer, if_pos rfl]
  rw [drop_prefix a b (fun t => f (P ++ a :: t)) Q _ (fun q => h P q R)]
  rw [transfer, if_pos rfl]
  rw [transfer_zero a b (fun t => f (P ++ a :: (Q ++ a :: t))) R (h P Q)]
  rw [Response.add_zero]

/-- The two words related by a transposition sum to zero. -/
theorem exchange_sum (a b : A) (f : List A → V) (P Q R : List A)
    (h : Excluded a f) (stable : PreservesZero a b f) :
    f (P ++ b :: (Q ++ a :: R)) + f (P ++ a :: (Q ++ b :: R)) = 0 := by
  rw [← two_positions a b f P Q R h]
  exact stable _ (h P Q R)

/-- With associative addition and additive inverses the exchange sum
gives the usual minus sign, for any two distinct positions in any list. -/
theorem exchange_sign [Neg V] (a b : A) (f : List A → V) (P Q R : List A)
    (h : Excluded a f) (stable : PreservesZero a b f)
    (assoc : ∀ r s t : V, (r + s) + t = r + (s + t))
    (inverse : ∀ r : V, r + -r = 0) :
    f (P ++ b :: (Q ++ a :: R)) = -f (P ++ a :: (Q ++ b :: R)) := by
  let x := f (P ++ b :: (Q ++ a :: R))
  let y := f (P ++ a :: (Q ++ b :: R))
  have sum : x + y = 0 := exchange_sum a b f P Q R h stable
  calc
    x = x + 0 := (Response.add_zero x).symm
    _ = x + (y + -y) := by rw [inverse]
    _ = (x + y) + -y := (assoc x y (-y)).symm
    _ = -y := by rw [sum, Response.zero_add]

end R2D.Addendum238.Exchange
