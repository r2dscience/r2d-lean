/-
R²D • Tests of minimality and of the receiving count
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.Limits

/-- Equality of the two lists of incidences, up to order, is local balance.
With a single removal the replacement is the same unordered pair. -/
theorem one_loss {X : Type} (a b c d : X) (h : [a,b].Perm [c,d]) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc : c ∈ [a,b] := h.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl
  · have h' := List.Perm.cons_inv h
    exact Or.inl ⟨rfl, by simpa using h'⟩
  · have h' := List.Perm.cons_inv ((List.Perm.swap _ _ []).trans h)
    exact Or.inr ⟨by simpa using h',rfl⟩

abbrev X := Fin 6
def xs : List X := [0,1,2,3,4,5]
def p (x : X) : X := ([1,0,3,2,5,4] : List X)[x.val]?.getD 0
def q (x : X) : X := ([5,2,1,4,3,0] : List X)[x.val]?.getD 0

/-- Reciprocal matchings on six alternatives, each with one partner per
point. Every old pair changes. -/
theorem larger_trade : ∀ x : X, p (p x) = x ∧ q (q x) = x ∧
    p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x := by decide

def rot (x : X) : X := x + 2
def mirror (x : X) : X := ([1,0,5,4,3,2] : List X)[x.val]?.getD 0

theorem common_changes : ∀ x : X,
    rot (rot (rot x)) = x ∧ mirror (mirror x) = x ∧
    p (rot x) = rot (p x) ∧ p (mirror x) = mirror (p x) ∧
    q (rot x) = rot (q x) ∧ q (mirror x) = mirror (q x) := by decide

theorem transitive_hexagon : ∀ x y : X,
    y ∈ [x, rot x, rot (rot x), mirror x, rot (mirror x), rot (rot (mirror x))] := by
  decide

def unused (x y : X) : Bool := y != x && y != p x && y != q x

theorem three_remaining_per_point : ∀ x : X, (xs.filter (unused x)).length = 3 := by
  decide

def third1 (x : X) : X := ([3,4,5,0,1,2] : List X)[x.val]?.getD 0
def third2 (x : X) : X := ([2,4,0,5,1,3] : List X)[x.val]?.getD 0

theorem different_completions :
    third1 0 ≠ third2 0 ∧ ∀ x : X,
    third1 (third1 x) = x ∧ third2 (third2 x) = x ∧
    unused x (third1 x) = true ∧ unused x (third2 x) = true := by decide

/-- Each classification groups the alternatives into three pairs. -/
def grp1 (x : X) : Nat := x.val / 2
def grp2 (x : X) : Nat := (x.val + 1) % 6 / 2

theorem pair_classification : ∀ x y : X,
    (grp1 x = grp1 y ↔ x = y ∨ p x = y) ∧
    (grp2 x = grp2 y ↔ x = y ∨ q x = y) := by decide

/-- Count changes by what is preserved. Each label is an unordered pair
of endpoints, so each agreeing label occurs twice in the ordered count. -/
def pairs : List (X × X) := xs.flatMap fun x =>
    (xs.filter fun y => x != y).map fun y => (x,y)
def same (l e : X × X) : Bool := e == l || e == (l.2,l.1)
def agreements (f : X × X → Bool) : Nat :=
    ((pairs.filter f).map fun e => (pairs.filter (same e)).length).sum

theorem unequal_totals :
    pairs.length = 30 ∧
    agreements (fun e => p e.1 == e.2) = 12 ∧
    agreements (fun e => q e.1 == e.2) = 12 ∧
    agreements (fun e => unused e.1 e.2) = 36 ∧
    agreements (fun _ => true) = 60 := by decide +kernel

/-- When P(4s)/P(s) is 2^(n-k), fourfold redistribution selects n=k+2.
The power law and the choice of invisible comparisons are inputs. -/
theorem projected_power (n k : Nat) (h : k ≤ n) :
    2 ^ (n-k) = (4:Nat) ↔ n = k + 2 := by
  have aux : ∀ m : Nat, 2^m = 4 ↔ m = 2 := by
    intro m
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m+3 =>
      have hpos : 0 < 2^m := Nat.pow_pos (by decide)
      rw [Nat.pow_add]
      change 2^m * 8 = 4 ↔ m + 3 = 2
      omega
  rw [aux]
  omega

end R2D.Limits
