import R2D214.Cycles

/-! The four return example. Each row starts and ends at 00. -/
namespace R2D214
open Wholes
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
def reversedQ : Block := shift (opposite qq) 2
def code (x : Block) : List Nat := x.map fun s => 2*s.1.toNat + s.2.toNat

theorem opening :
    code qq = [0,1,3,2,3,1,3,2] ∧ code reversedQ = [0,1,0,2,0,1,3,2] ∧
    size reversedQ = (3,4,1) ∧
    tally [qq,qq,reversedQ,reversedQ] = (8,16,8) ∧
    tally [qq,qq,qq,reversedQ] = (6,16,10) := by decide +kernel

theorem opening_pair :
    AtMark root qq ∧ AtMark root reversedQ ∧ Partners qq reversedQ :=
  ⟨certified (by decide +kernel),certified (by decide +kernel),2,by decide,rfl⟩
end R2D214
