/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Switches

/-!
Four and five switches. The sign functions are arbitrary away from
the tested interior positions. Finite examples use kernel reduction.
-/
namespace R2D228.Experiments
open R2D228.Switches

theorem four_iff (s : Nat → Bool) :
    Repeats 4 s ↔ s 1 = false ∧ s 2 = false ∧ s 3 = false := by
  rw [repeats_iff s (by decide : 0 < 4)]
  change C 4 s 3 ∣ A 4 s 3 ↔ _
  simp only [C,A,product]
  cases s 1 <;> cases s 2 <;> cases s 3 <;> decide

theorem five_iff (s : Nat → Bool) :
    Repeats 5 s ↔ (s 1 = false ∧ s 2 = false ∧ s 3 = false ∧ s 4 = false) ∨
      (s 1 ≠ s 4 ∧ (s 2 = false ∨ s 3 = false)) := by
  rw [repeats_iff s (by decide : 0 < 5)]
  change C 5 s 4 ∣ A 5 s 4 ↔ _
  simp only [C,A,product]
  cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> decide

def flipFirst (i : Nat) := decide (i = 1)

theorem four_first : ¬ Repeats 4 flipFirst := by
  rw [four_iff]
  decide

theorem five_first : Repeats 5 flipFirst := by
  rw [five_iff]
  decide

def readBit (m i : Nat) := m.testBit (i-1)
def roundValue (N m : Nat) :=
  let a := A N (readBit m) (N-1)
  let c := C N (readBit m) (N-1)
  if c ∣ a then a/c else 0

theorem four_values :
    (List.range 8).map (roundValue 4) = [16,0,0,0,0,0,0,0] := by decide

theorem five_values :
    (List.range 16).map (roundValue 5) = [25,4,0,1,0,1,0,0,4,0,1,0,1,0,0,0] := by decide

theorem four_cuts :
    A 4 straight 1*3 = C 4 straight 1*8 ∧
    A 4 straight 2*3 = C 4 straight 2*18 ∧
    A 4 straight 3*3 = C 4 straight 3*48 := by decide

theorem four_failure :
    A 4 flipFirst 1*32 = C 4 flipFirst 1*12 ∧
    A 4 flipFirst 2*32 = C 4 flipFirst 2*27 ∧
    A 4 flipFirst 3*32 = C 4 flipFirst 3*72 ∧
    ¬ C 4 flipFirst 2 ∣ A 4 flipFirst 2*72 := by decide

theorem four_single_inversions :
    4*A 4 (readBit 1) 3 = 9*C 4 (readBit 1) 3 ∧
    81*A 4 (readBit 2) 3 = 256*C 4 (readBit 2) 3 ∧
    4*A 4 (readBit 4) 3 = 9*C 4 (readBit 4) 3 := by decide

theorem five_cuts :
    A 5 straight 1*2 = C 5 straight 1*5 ∧
    A 5 straight 2*2 = C 5 straight 2*10 ∧
    A 5 straight 3*2 = C 5 straight 3*20 ∧
    A 5 straight 4*2 = C 5 straight 4*50 := by decide

theorem five_decrease :
    A 5 flipFirst 1*5 = C 5 flipFirst 1*2 ∧
    A 5 flipFirst 2*5 = C 5 flipFirst 2*4 ∧
    A 5 flipFirst 3*5 = C 5 flipFirst 3*8 ∧
    A 5 flipFirst 4*5 = C 5 flipFirst 4*20 := by decide

theorem decreasing_first_all_rounds (n : Nat) :
    2 * (5 * 4^n) = 5 * (2 * 4^n) ∧
    2 * (2 * 4^n) = 4 * 4^n ∧
    2 * (4 * 4^n) = 8 * 4^n ∧
    5 * (8 * 4^n) = 2 * (5 * 4^(n+1)) ∧
    2 * 4^n < 5 * 4^n := by
  have h : 0 < 4^n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]
  omega

end R2D228.Experiments
