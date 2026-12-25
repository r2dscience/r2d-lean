import R2D211

/-! Concrete regression examples. The general statements are in R2D211/. -/
open R2D211

-- Both correspondences of the two indexed crossings.
example : Links.Fits 2 1 1 0 := by rw [Links.sharp]; decide
example : Links.Fits 2 1 1 1 := by rw [Links.sharp]; decide
example : ¬ Links.Fits 2 1 1 2 := by rw [Links.sharp]; decide

-- Two inputs and four action rules.
example : (Route.pure false true, Route.pure true false) = (true,false) := by decide
example : (Route.direct false true, Route.direct true false) = (false,true) := by decide
example : (Route.hybrid true false true, Route.hybrid true true false) = (false,false) := by decide
example : (Route.hybrid false false true, Route.hybrid false true false) = (true,true) := by decide

-- An apparent absence of change and an apparent presence of a route.
example : (false ^^ false) = (true ^^ true) := by decide
example : Route.direct false false ≠ Route.direct true true := by decide
example : ∀ h p, Route.direct h p = h := by decide

-- Lost matching, fixed reference and all admissible completions.
example : ¬ Links.Fits 4 3 2 0 := by rw [Links.sharp]; decide
example : Links.Fits 4 3 2 1 := by rw [Links.sharp]; decide
example : Links.Fits 4 3 2 2 := by rw [Links.sharp]; decide
example : ¬ Pairing.Feasible 4 2 2 1 := by rw [Pairing.four_cases]; decide
example : Pairing.Feasible 4 2 2 4 := by rw [Pairing.four_cases]; decide
example : Completions.tables.length = 16 := Completions.sixteen.2
example : Completions.operative (Whole.Crossing.act .follow) = 1 := by decide
example : Completions.operative (Whole.Crossing.act .either) = 0 := by decide
example : Completions.ok (Whole.Crossing.act .either) := by
  intro i h p
  exact ⟨(Whole.Crossing.same_observations i h p).1.symm,
    (Whole.Crossing.same_observations i h p).2.symm⟩

-- Profiling and opposite pairs.
example : (Common.words 4).length = 16 := by rw [Common.word_count]
example : (Common.words 0).length = 1 := by decide
example : (Common.questions (fun b : Bool => if b then (0 : Fin 2) else 1)).length = 4 := by decide
example : Partners.meet (Partners.single (1 : Fin 2)) (Partners.single 1) := by
  rw [Partners.right]; decide
example : ¬ Partners.meet (Partners.single (0 : Fin 2)) (Partners.single 1) := by
  rw [Partners.right]; decide
example : Counts.remaining [true,false] (fun _ => false) id = 1 := by decide
example : Counts.remaining [true,false] id id = 0 := by decide
example : Counts.remaining [Common.Case.one,.two,.three] Common.read Common.key = 1 := by decide

-- Independent test records and the three-entry example.
example : OneTrial.pairs (fun x => x.1) = 2 := by decide
example : OneTrial.pairs (fun x => x.2) = 2 := by decide
example : Locality.agreements .playback true = 8 := by decide
example : Locality.agreements .cue true = 4 := by decide
example : Locality.pairCount .xp .playback false true false = 2 := by decide
example : Locality.pairCount .xp .cue false true false = 2 := by decide
example : Locality.jointCount .playback false true true false = 2 := by decide
example : Locality.jointCount .cue false true true false = 1 := by decide
example : Inquiry.Trigger.response (some 7) 7 = true := by decide
example : Inquiry.Trigger.response (some 7) 6 = false := by decide
example : Inquiry.Trigger.response none 7 = false := by decide
