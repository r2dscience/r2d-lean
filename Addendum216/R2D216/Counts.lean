import Std
/-!
The four nonnegative pair counts are x,y,u,v. The recursion below enumerates
each solution to x+y+u+v=n once, with v as remainder. The correspondence
to rows and the multiplicities for the three sums are proved in the text.
The independent Python calculation instead starts from the six labels.
-/
namespace R2D216.Enumeration

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def four (n : Nat) (weight : Nat → Nat → Nat → Nat → Nat) : Nat :=
  ((List.range (n+1)).map fun x =>
    ((List.range (n-x+1)).map fun y =>
      ((List.range (n-x-y+1)).map fun u =>
        weight x y u (n-x-y-u)).sum).sum).sum

def signs (x : Nat) := if x = 0 then 1 else 2
def oddCount (u : Nat) := 2*u-1

def minimalWeight (x y u v : Nat) : Nat :=
  if x+y+oddCount u+oddCount v ≤ 12 then signs x * signs y else 0

/-- For max(a,f)=x there are 2x+1 ordered choices for the two counts.
With odd B and E the two remaining indices count pairs after
subtracting one B and one E. -/
def errorWeight (x y _u _v : Nat) : Nat := (2*x+1)*(2*y+1)

theorem good_weight : four 6 (fun _ _ _ _ => 1) = 84 := by decide +kernel
theorem minimal_weight : four 7 minimalWeight = 342 := by decide +kernel
theorem error_weight : four 5 errorWeight = 560 := by decide +kernel
theorem certificate_weight :
    four 6 (fun _ _ _ _ => 1) + four 7 minimalWeight = 426 := by
  rw [good_weight, minimal_weight]

end R2D216.Enumeration
