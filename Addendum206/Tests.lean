import R2D206

open R2D206 Multiplicity

example : coefficient 1 = 4 := by norm_num [coefficient, peak, Nat.choose]
example : coefficient 2 = 32/9 := by norm_num [coefficient, peak, Nat.choose]
example : Bounds.lower coefficient 2 = 28/9 := by
  norm_num [Bounds.lower, coefficient, peak, Nat.choose]
example : Reversal.D (fun x => (Counter.score x : ℝ)) Counter.u Counter.v = 20 :=
  Counter.mixed_difference
example : Reversal.Passes (fun x => (Examples.parityCount x : ℝ)) := Examples.parity_passes
example : Examples.parityCount (2,0) ≠ 4 * Examples.parityCount (1,0) := by
  rw [Examples.parity_failure.1, Examples.parity_failure.2]
  decide
example (z : ℂ) : Examples.exchange (Examples.exchange z) = z := Examples.twice _

example : (Assignments.fiber 2 2).card = 6 := Assignments.four_places.2.1
example : (Assignments.separate (Assignments.fiber 2 2)).card = 36 :=
  Assignments.four_places.2.2.2.1
example : (Assignments.together (Assignments.fiber 2 2)).card = 6 :=
  Assignments.four_places.2.2.2.2.2
