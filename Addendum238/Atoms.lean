/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Addendum 238. Magnetic projections in open subshells.

Each entry records (M_L, 2 M_S). Repeated entries in a list count
independent selections with the same projection. Binary occupancy of
each complete mode and the conventional projection ranges of LS terms
are inputs. The equalities here do not determine energies or term order.
-/
namespace R2D.Addendum238.Atoms

abbrev Projection := Int × Int

def plus (a b : Projection) : Projection := (a.1 + b.1, a.2 + b.2)

/-- The two arguments of an LS term are L and twice S.
The spin multiplicity is the second argument plus one. -/
def multiplet (l twoS : Nat) : List Projection :=
  (List.range (2*l+1)).flatMap fun (i : Nat) =>
    (List.range (twoS+1)).map fun (j : Nat) =>
      ((i : Int) - l, 2*(j : Int) - twoS)

/-- One spin-1/2 mode for each combination of m_l and spin projection. -/
def modes (l : Nat) : List Projection := multiplet l 1

/-- Choose k distinct entries of one subshell. At each step include
the first available mode once or omit it. In both branches only the
remaining modes are available for the rest of that selection. -/
def select : Nat → List Projection → List Projection
  | 0, _ => [(0, 0)]
  | _+1, [] => []
  | k+1, p :: ps => (select k ps).map (plus p) ++ select (k+1) ps

/-- Two different radial subshells make the two selections independent. -/
def combine (u v : List Projection) : List Projection :=
  u.flatMap fun a => v.map (plus a)

def before (a b : Projection) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

def put {A : Type} (le : A → A → Bool) (x : A) : List A → List A
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: put le x ys

def sort {A : Type} (le : A → A → Bool) : List A → List A
  | [] => []
  | x :: xs => put le x (sort le xs)

theorem put_perm {A : Type} (le : A → A → Bool) (x : A) (xs : List A) :
    (put le x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sort_perm {A : Type} (le : A → A → Bool) (xs : List A) :
    (sort le xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    exact (put_perm le y (sort le ys)).trans (List.Perm.cons y ih)

def frequency {A : Type} [DecidableEq A] (xs : List A) (x : A) : Nat :=
  xs.count x

/-- Agreement includes the number of selections and the complete
multiplicity function, with no restriction on the queried projection. -/
def Matches (selected terms : List Projection) (size : Nat) : Prop :=
  selected.length = size ∧ ∀ p : Projection, frequency selected p = frequency terms p

/-- Sorting gives a certificate for all projection counts at once. -/
theorem by_sort {selected terms : List Projection} {size : Nat}
    (number : selected.length = size)
    (sorted : sort before selected = sort before terms) :
    Matches selected terms size := by
  have first := sort_perm before selected
  rw [sorted] at first
  have same := first.symm.trans (sort_perm before terms)
  exact ⟨number, fun p => same.count_eq p⟩

theorem s_modes : modes 0 = [(0,-1), (0,1)] := by decide

theorem p_modes : modes 1 = [(-1,-1), (-1,1), (0,-1), (0,1), (1,-1), (1,1)] := by
  decide

/-- Helium 1s² gives the singlet S term. -/
theorem helium_same : Matches (select 2 (modes 0)) (multiplet 0 0) 1 := by
  apply by_sort <;> decide

/-- Helium 1s 2s gives singlet and triplet S terms. -/
theorem helium_distinct :
    Matches (combine (modes 0) (modes 0)) (multiplet 0 0 ++ multiplet 0 2) 4 := by
  apply by_sort <;> decide

/-- Carbon 2p² gives singlet S, singlet D and triplet P. -/
theorem carbon_same :
    Matches (select 2 (modes 1))
      (multiplet 0 0 ++ multiplet 2 0 ++ multiplet 1 2) 15 := by
  apply by_sort <;> decide

/-- Carbon 2p 3p gives the singlet and triplet of each of S, P and D. -/
theorem carbon_distinct :
    Matches (combine (modes 1) (modes 1))
      (multiplet 0 0 ++ multiplet 0 2 ++ multiplet 1 0 ++
       multiplet 1 2 ++ multiplet 2 0 ++ multiplet 2 2) 36 := by
  apply by_sort <;> decide

/-- Nitrogen 2p³ gives quartet S, doublet D and doublet P. -/
theorem nitrogen_three :
    Matches (select 3 (modes 1))
      (multiplet 0 3 ++ multiplet 2 1 ++ multiplet 1 1) 20 := by
  apply by_sort <;> decide

/-- Sort the orbital projections retained at one fixed value of 2 M_S. -/
def nitrogen_slice (s : Int) : List Int :=
  sort (fun a b => decide (a ≤ b)) (((select 3 (modes 1)).filter (fun p => p.2 == s)).map Prod.fst)

theorem nitrogen_high : nitrogen_slice 3 = [0] := by decide

theorem nitrogen_half : nitrogen_slice 1 = [-2,-1,-1,0,0,0,1,1,2] := by decide

/-- Sum the number of spin-resolved modes for angular orders 0 to n−1. -/
def shell : Nat → Nat
  | 0 => 0
  | n+1 => shell n + 2*(2*n+1)

theorem shell_capacity (n : Nat) : shell n = 2*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shell, ih, Nat.mul_succ (2*(n+1)), Nat.mul_succ 2 n, Nat.add_mul]
    omega

end R2D.Addendum238.Atoms
