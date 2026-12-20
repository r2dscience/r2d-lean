import R2D181

/-! Small regression tests against the public theorem statements. -/
open R2D R2D.Stairs

-- These initially different arrangements remain indistinguishable
-- under every finite sequence of reversals, including no reversal.
example (w : List Side) :
    reversals.answer (false, false) w = reversals.answer (true, true) w :=
  (reversal_class (false, false) (true, true)).mpr rfl w

-- The very same two arrangements separate after a single new instruction.
example : extended.answer (false, false) [.setDown] = false := rfl
example : extended.answer (true, true) [.setDown] = true := rfl

-- Merging the two dark arrangements is impossible even for an arbitrarily
-- large model once the new instruction is admitted.
example {Z : Type} (t : System Z Command Bool) (e : Position → Z)
    (h : Exact extended t e) : e (false, false) ≠ e (true, true) := by
  intro heq
  have hne : (false, false) ≠ (true, true) := by decide
  exact hne (extended_separates h heq)

-- The bounds are attained, and the next smaller sizes are impossible.
example : Fits reversals 2 := addendum181.1.1
example : ¬ Fits reversals 1 := by
  intro h
  exact (by decide : ¬ (2 ≤ 1)) (addendum181.1.2 1 h)

example : Fits extended 4 := addendum181.2.1
example : ¬ Fits extended 3 := by
  intro h
  exact (by decide : ¬ (4 ≤ 3)) (addendum181.2.2 3 h)

-- The two initially dark arrangements supply different movement readings.
example : moved (false, false) .setDown = false := rfl
example : moved (true, true) .setDown = true := rfl
