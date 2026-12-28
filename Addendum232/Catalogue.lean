/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
An unrestricted catalogue of binary patterns on m labelled positions.
The two inverse laws give exactly 2^m patterns, including the one empty
pattern when m = 0. The first position is the least significant digit.
-/
namespace R2D.Addendum232.Catalogue

def value : List Bool → Nat
  | [] => 0
  | b :: w => 2 * value w + (if b then 1 else 0)

def digits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, k => (k % 2 == 1) :: digits m (k / 2)

theorem value_bound (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem digits_length (m k : Nat) : (digits m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => rw [digits, List.length_cons, ih]

theorem value_digits (m k : Nat) (h : k < 2 ^ m) : value (digits m k) = k := by
  induction m generalizing k with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [digits, value]
    omega
  | succ m ih =>
    rw [Nat.pow_succ] at h
    rw [digits, value, ih (k / 2) (by omega)]
    simp only [beq_iff_eq]
    split <;> omega

theorem digits_value (w : List Bool) : digits w.length (value w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, value, digits]
    have half : (2 * value w + (if b then 1 else 0)) / 2 = value w := by split <;> omega
    rw [half, ih]
    congr 1
    cases b <;> simp <;> omega

def encode (m : Nat) (w : List Bool) (h : w.length = m) : Fin (2 ^ m) :=
  ⟨value w, by rw [← h]; exact value_bound w⟩

def decode {m : Nat} (i : Fin (2 ^ m)) : List Bool := digits m i.val

theorem decode_length {m : Nat} (i : Fin (2 ^ m)) : (decode i).length = m :=
  digits_length m i.val

theorem encode_decode {m : Nat} (i : Fin (2 ^ m)) :
    encode m (decode i) (decode_length i) = i :=
  Fin.ext (value_digits m i.val i.isLt)

theorem decode_encode (m : Nat) (w : List Bool) (h : w.length = m) :
    decode (encode m w h) = w := by
  subst m
  exact digits_value w

end R2D.Addendum232.Catalogue
