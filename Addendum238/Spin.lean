/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
The three spatial orbitals A, B, C are resolved into modes 0,1, 2,3, 4,5.
Even labels denote up. An orientation is fixed by increasing mode number.
A test reads a basis selection with an arbitrary integer value.
-/
namespace R2D.Addendum238.Spin

abbrev Test := List Nat → Int

/-- For a spin-preserving move from i to i+2, only i+1 can intervene. -/
def move (i : Nat) (t : List Nat) (f : Test) : Int :=
  if i ∈ t ∧ i+2 ∉ t then
    let next := ((i+2) :: t.erase i).mergeSort
    if i+1 ∈ t then -f next else f next
  else 0

def change (i : Nat) (t : List Nat) (f : Test) : Int :=
  move i t f + move (i+1) t f

def start : List Nat := [0,1,2]

def u (f : Test) : Int := change 0 start (fun t => change 2 t f)
def w (f : Test) : Int := change 2 start (fun t => change 0 t f)

/-- The spin strings end with the down spin on B or C. -/
theorem first_route (f : Test) : u f = f [0,3,4] - f [0,2,5] := by
  simp [u,change,start,move,List.erase,List.mergeSort]
  omega

/-- The down spin is now on B or A. -/
theorem second_route (f : Test) : w f = f [0,3,4] - f [1,2,4] := by
  simp [w,change,start,move,List.erase,List.mergeSort]
  omega

def probe (t s : List Nat) : Int := if s = t then 1 else 0

def inner (r s : Test → Int) : Int :=
  r (probe [1,2,4])*s (probe [1,2,4]) +
  r (probe [0,3,4])*s (probe [0,3,4]) +
  r (probe [0,2,5])*s (probe [0,2,5])

theorem gram : inner u u = 2 ∧ inner u w = 1 ∧ inner w u = 1 ∧ inner w w = 2 := by
  simp [inner, first_route, second_route, probe]

theorem square_area : inner u u * inner w w - inner u w * inner w u = 3 := by
  rw [gram.1, gram.2.1, gram.2.2.1, gram.2.2.2]
  decide

/-- The normalized squared overlap is 1/4, with the denominators cleared. -/
theorem overlap : 4 * (inner u w)^2 = inner u u * inner w w := by
  rw [gram.1, gram.2.1, gram.2.2.2]
  decide

end R2D.Addendum238.Spin
