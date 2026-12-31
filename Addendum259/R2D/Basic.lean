import Std

/-! Common definitions for Addendum 259.
A bit records whether the selected sign is negative.  The letters A, B,
C and D stand for ++, +-, -+ and -- respectively.
-/
namespace R2D.Addendum259

abbrev State := Bool × Bool

def A : State := (false, false)
def B : State := (false, true)
def C : State := (true, false)
def D : State := (true, true)

def states : List State := [A, B, C, D]

def row (s : State) : Bool := s.1
def col (s : State) : Bool := s.2
def step (s : State) : State := (s.1, !s.2)
def sign (b : Bool) : Int := if b then -1 else 1

def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iter f n x)

end R2D.Addendum259
