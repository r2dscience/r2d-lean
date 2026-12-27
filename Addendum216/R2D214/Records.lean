import R2D214.Wholes
namespace R2D214
open Wholes
set_option autoImplicit false
abbrev Block := List State
abbrev Row := List Block
abbrev Marks := List State
abbrev Counts := Nat × Nat × Nat

def mark (x : Block) : State := x.headD root
def AtMark (s : State) (x : Block) : Prop := x ∈ catalogue ∧ mark x = s
def Fits : Marks → Row → Prop
  | [], [] => True
  | s::ms, x::xs => AtMark s x ∧ Fits ms xs
  | _, _ => False
def shift (x : Block) (j : Nat) := x.drop j ++ x.take j
def opposite (x : Block) : Block := x.map (fun s => (!s.1,!s.2))
def Partners (x y : Block) : Prop := ∃ j : Nat, j < 8 ∧ y = shift (opposite x) j
def delta (x : Block) : Int := ((size x).2.2 : Int) - 2
def drift (xs : Row) : Int := (xs.map delta).sum
def marks : Marks := catalogue.map mark
end R2D214
