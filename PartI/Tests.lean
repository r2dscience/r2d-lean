import R2DPartI

/-! Regression checks for the foundations and the worked coin example. -/
set_option autoImplicit false

open R2D.PartI
open scoped Classical

-- One label can have an empty fiber. It contributes zero to the sum.
example : (Boundary.unrestricted (fun _ : Unit => false)).W true = 0 := by
  rw [Boundary.unrestricted_W, fiberCount]
  simp

-- Empty admissible set and fully admitted singleton.
example : (⟨fun _ : Unit => False, fun _ => true⟩ : Boundary Unit Bool).theta = 0 := by
  simp [Boundary.theta, Boundary.Micro]
example : (Boundary.unrestricted (fun _ : Unit => false)).theta = 1 := by
  rw [Boundary.theta_all _ (fun _ => trivial), Fintype.card_unit]

-- An overlapping relation does not satisfy the partition premise.
example : ¬ Compatibility.Partitions (fun (_ : Bool) (_ : Unit) => True) := by
  intro hp
  obtain ⟨i, _, hu⟩ := hp ()
  exact Bool.false_ne_true ((hu false trivial).trans (hu true trivial).symm)

-- Distinguishable local paths, one readable result.
example : ¬ Carry.Determines (Carry.Reading.peerEntry (D := Carry.Example.parity)) Carry.kappa :=
  Carry.Example.peer_alone_insufficient

-- Exact counts on the canonical landscape and its empty or extreme cases.
example : (CoinBoundary.coins 10).theta = 1024 := (CoinBoundary.native_card 10).trans rfl
example : (CoinBoundary.coins 10).W 5 = 252 := by
  rw [CoinBoundary.native, Coins.W_eq_choose]
  decide
example : (CoinBoundary.coins 10).W 6 = 210 := by
  rw [CoinBoundary.native, Coins.W_eq_choose]
  decide
example : Coins.W 10 11 = 0 := by rw [Coins.W_eq_choose]; decide
example : Coins.extension 10 9 0 1 = 0 := by rw [Coins.extension, if_neg (by decide)]
example : Coins.extension 10 9 100 9 = 0 := by
  rw [Coins.extension_eq_choose, if_pos (by decide), Nat.choose_eq_zero_of_lt (by decide)]
example : Fintype.card (CoinBoundary.Whole 10 9 0) = 1 := by
  rw [CoinBoundary.whole_card]
  rfl

-- Adjacent choices of source can be unreadable from the same macrostate.
example : ({0} : Finset (Fin 2)) ≠ {1} ∧
    Coins.classify ({0} : Finset (Fin 2)) = Coins.classify {1} :=
  Coins.source_unresolved (x := ∅) (a := 0) (b := 1) (by simp) (by simp) (by decide)

-- The two thresholds, checked from both sides.
example : Coins.extension 10 9 50 6 < Coins.extension 10 9 50 5 :=
  (Coins.extension_threshold 50 (by decide) (by decide)).2.mpr (by decide)
example : Coins.extension 10 9 51 5 < Coins.extension 10 9 51 6 :=
  (Coins.extension_threshold 51 (by decide) (by decide)).1.mpr (by decide)
example : Coins.slice 10 9 54 6 < Coins.slice 10 9 54 5 :=
  (Coins.slice_threshold 54 (by decide) (by decide)).2.mpr (by decide)
example : Coins.slice 10 9 55 5 < Coins.slice 10 9 55 6 :=
  (Coins.slice_threshold 55 (by decide) (by decide)).1.mpr (by decide)
example : Coins.slice 10 9 60 6 * 216 = Coins.slice 10 9 60 5 * 275 :=
  Coins.forward_slice
example : 0 < Real.log (154 / 63) := CoinBoundary.at_sixty_then_forty.2.2

-- Loss is zero for an equal pair, positive for a strictly oriented pair.
example : Readings.loss 3 3 = 0 :=
  (Readings.occurrence_loss (by norm_num : (0 : ℝ) < 3) le_rfl).2.2.1.mpr rfl
example : 0 < Readings.loss 3 2 :=
  (Readings.occurrence_loss (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 3)).2.2.2.2.mpr (by norm_num)

-- The exact finite example keeps both postulates in the hypotheses.
example {η a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p₃ : Realization.FiniteEfficiency η 5 5)
    (p₅ : Realization.SecondLaw (Real.log (b / a)) η) :
    b / a = 36 / 25 :=
  (Support.background_example ha hb p₃ p₅).2.2

-- The same path is admitted in one enclosing relation and excluded in another.
example : ¬ Returns.IsClosure (S := fun _ => Bool)
    (Returns.startsAt true) false (Returns.roundTrip false) :=
  Returns.closure_depends_on_relation.2.1

-- Six-postulate study. Fixed counts, alternative readings and obstructions.
example : Occupied.joint Occupied.left = 10 ∧ Occupied.joint Occupied.right = 6 :=
  Occupied.counter_counts.2.2.2.2.2.2

example : Fintype.card (ExtensionTests.Test false true) = 3 := by
  have h := (ExtensionTests.optimal false true).1
  simp only [Fintype.card_bool] at h
  omega

example (a b : Fin 2 → Bool → ℕ) :
    ∃ (w v : Bool → ℕ), (∀ x, 0 < w x) ∧ (∀ y, 0 < v y) ∧
      ¬ ExtensionTests.Common w v ∧ ∀ t, ExtensionTests.Agrees w v (a t) (b t) :=
  ExtensionTests.too_few a b (by simp)

example : Realization.factor 5 5 * Realization.factor 6 4 = 1 :=
  BinaryLegs.five_each.2.2.2

example : Realization.RecurrenceLaw (Realization.asymmetry (2*1) (1*0)) 1 1 (1 + 1/2) 2 3 :=
  RecurrenceMeasure.Six.three_to_two 1

example : ¬ Realization.RecurrenceLaw (Real.log 2) (Real.log 3) 0 1 7 11 :=
  RecurrenceTests.log_two_three_impossible _ _ _ (by decide) (by simp)

example : ¬ Realization.SecondLaw (Real.log (1 / 1)) (25 / 36) :=
  Background.distinct_tests.1.2

example : TerminalOrientation.imbalance
    (TerminalOrientation.backwards TerminalOrientation.examplePath)
    (TerminalOrientation.finish TerminalOrientation.examplePath) = -1 := by
  rw [TerminalOrientation.back_imbalance,
    (TerminalOrientation.recover_finish TerminalOrientation.example_open _).mpr rfl]

example : Real.log 2 * 1 ≠ WorkedCycle.dΦ := WorkedCycle.coexistence.2.2.2.2.2

-- Tests of the hypotheses that can be derived from recursive replacement.
example (x y : Alternating.Tag) :
    StableReading.final OneComparison.blank OneComparison.ways x y ↔ x.fromH = y.fromH :=
  OneComparison.forced x y

example (x y : Alternating.Tag) :
    StableReading.final OneComparison.blank OneComparison.pooled x y :=
  OneComparison.undistinguished x y

example : Alternating.tour.length = 16 := Alternating.tour_counts.1

example :
    OneComparison.error 3 3 Alternating.tour = Real.log 2 ∧
    OneComparison.error 2 4 Alternating.tour = 0 := by
  simpa using OneComparison.opposed_errors (n := 1) (by decide)

example (F : ℕ → ℕ) (h : CountRules.Rule F) (h₅ : F 5 = 1) : F 31 = 1 := by
  rw [((CountRules.split_iff h (show 1 < 5 by decide)).1.mp h₅)]
  rfl

example (F : ℕ → ℕ) (h : CountRules.Rule F) (h₃ : F 3 = 3) : F 17 = 17 := by
  rw [((CountRules.split_iff h (show 1 < 3 by decide)).2.mp h₃)]
  rfl

example : ¬ JointReading.Joint (id : Bool → Bool) (fun _ : Bool => ()) :=
  JointReading.separate_insufficient.2.2.2

example : SlotChoice.reduced.card = 11 := SlotChoice.same_projections.2.2.2.2.2.1

example : PairedChoice.ratio (PairedChoice.pooled 1 1) = 1/2 :=
  PairedChoice.one.2.1

example : ¬ ComparisonGraph.Fits (id : Bool → Bool) id
    (fun i => if i then 2 else 1) (fun i => if i then 1 else 2) :=
  ComparisonGraph.separated_example.2

example : ¬ Realization.SecondLaw (Real.log ((8 : ℝ) / 4))
    ((Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 4)) := by
  open BackgroundChoice.Eight in
    exact (minimum_does_not_force_P5 minima.1 minima.2).2.2

-- Carried occurrences, coexisting words and incomplete passages.
example : NetReduction.SameEffect ([true] ++ [true]) [] :=
  (NetReduction.two_wholes true).2.1

example : ¬ NetReduction.Reduced [true,true] :=
  (NetReduction.two_wholes true).2.2

example : CarriedIdentity.vocabulary.length = 25 := CarriedIdentity.size

example (f : List ℕ → Fin 5) (h : CarriedIdentity.Separates f) :
    f [1,4,1] = f [4] :=
  CarriedIdentity.forced h (by simp) (w := [1,4,1]) (by decide +kernel)

example : (NetMarks.word [0,1,2,13,14]).count 8 = 1 :=
  NetMarks.division_once (by decide) (by decide)

example : OtherPassage.Complete OtherPassage.alternate := OtherPassage.both_complete.2

example : ¬ OtherPassage.agrees [[0,1,2,9,10]] OtherPassage.localWords := by
  apply (OtherPassage.boundary_matters _ _ (by decide)).2
  intro d hd
  rw [List.mem_singleton.mp hd]
  decide

example : BlockOccupancy.native 8 = 5 := BlockOccupancy.five_words (by decide)

example : BlockOccupancy.Every BlockOccupancy.weighted := BlockOccupancy.nonzero_bias.1

example : ¬ BlockOccupancy.Every List.length := BlockOccupancy.length_fails

example : Real.log (((200 : ℕ) + (2 : ℝ)) / 200) ≤ 1 / 100 := by
  simpa using PartialPassages.tolerance (n := 200) (by decide) (ε := 1 / 100) (by norm_num)

example : ∃ bits, bits.length = 64 ∧
    OccurrenceCuts.tokens none OccurrenceCuts.occupied bits true = 17 ∧
    OccurrenceCuts.tokens none OccurrenceCuts.occupied bits false = 31 :=
  (OccurrenceCuts.feasible_48 17 31 rfl).mpr (by decide)

example (bits : List Bool) :
    OccurrenceCuts.tokens none (Alternating.tour.map Alternating.Tag.fromH) bits true = 8 :=
  (OccurrenceCuts.tour_forced bits).2.1

example {B : Type} (i s : WholeCounts.Counts B) (rows : List B)
    (ne : rows ≠ []) (hi : WholeCounts.Live i rows) (hs : WholeCounts.Live s rows)
    (h : WholeCounts.Uniform i s rows) : WholeCounts.Common s rows :=
  ((WholeCounts.uniform_iff ne hi hs).mp h).2

example : (StructuralExample.actual StructuralExample.four).occupancy true = 4 :=
  StructuralExample.observed.1

example : StructuralExample.catalogue.card = 15 := StructuralExample.possible_counts.1

example : FivePlaces.degree FivePlaces.one StructuralExample.three = 2 :=
  FivePlaces.sample_counts.2.1

example : MajorityDepth.ways 9 4 2 2 = 79 := MajorityDepth.nine.2.2.1

example : MajorityDepth.ways 9 4 2 3 = 51 := MajorityDepth.nine.2.2.2

example : CountedChanges.minority (CountedChanges.initial 9 3) = 3 :=
  CountedChanges.realize (by decide)

example : SimultaneousChoices.choices [1,2,6,9,1,6,6] 2 = 383 :=
  SimultaneousChoices.middle.2.2.2.2.1

example {w t : ℕ → ℝ} (h : PositionWeights.Fits PositionWeights.five w t) :
    PositionWeights.Vanishes w t := PositionWeights.signed h

example {w t : ℕ → ℕ} (h : PositionWeights.Fits PositionWeights.three w t) :
    PositionWeights.Vanishes w t :=
  PositionWeights.nonnegative h (fun _ _ => Nat.zero_le _)

example : ¬ ProfileLaw.Connected ProfileLaw.edges := ProfileLaw.disconnected.1

example : PreservedExpression.Preserves CoverExample.balanced := CoverExample.both_preserve.1

example : PreservedExpression.Law CoverExample.balanced CoverExample.bData CoverExample.aData 0 :=
  CoverExample.stable_law 0

example : ¬ PreservedExpression.Law CoverExample.uneven CoverExample.bData CoverExample.aData 0 :=
  CoverExample.stable_failure 0

-- Additional cross-postulate checks for the six-postulate study.
example : Convergence.UniformP1 1 1 ResolvedRecords.left ResolvedRecords.right
    ResolvedRecords.swap := ResolvedRecords.alternating.1

example (menu : Finset (ℝ × ℝ)) :
    ¬ ResolvedRecords.Available ResolvedRecords.left ResolvedRecords.right
      ResolvedRecords.swap menu := ResolvedRecords.alternating.2.2 menu

open MatchedExtensions in
example : EnclosingCover.bias (input B) (input A) = Real.log 2 := bias_two

open MatchedExtensions in
example : PreservedExpression.Law grouped (input B) (input A) 0 := grouped_law _

open MatchedExtensions in
example : ¬ PreservedExpression.Law separate (input B) (input A) (0,0,false) :=
  separate_failure _

example : 0 < LegConsistency.increment 5 :=
  (LegConsistency.increment_bounds (by decide : 0 < 5)).1

example : Fintype.card (Subtype OpposedExchange.half) = 2 :=
  OpposedExchange.half_counts.1

example : RecurrenceClosure.Balanced RecurrenceClosure.comparisons :=
  RecurrenceClosure.balanced_six

example : ¬ RecurrenceClosure.Balanced RecurrenceClosure.chain :=
  RecurrenceClosure.three_entries.2.2.2.2

open BackgroundRoutes in
example : Laws (Triangle (diag 1) (diag 2)) squareCounts := agreement

open BackgroundRoutes in
example : ¬ ∃ b, Laws (Triangle (diag 0) (diag 0)) b := conflict

example : TerminalPath.Chain 25 36 2 (fun j => if j = 0 then 625 else
    if j = 1 then 900 else 1296) := TerminalPath.two_steps.2.2

example : ¬ OrientationSource.Reaches OrientationSource.shared 0 :=
  OrientationSource.unique_without_forward.2

example : JointRealization.Local 2 3 4 1 := JointRealization.contexts
  (by decide) (by decide) (by decide) (by decide)

example : JointRealization.net 3 4 ≠ JointRealization.diff 6 12 :=
  JointRealization.example_counts.2.2.2.2

example : JointRealization.TwoLevels 6 12 :=
  (JointRealization.simultaneous Unit (i:=2) (k:=3) (d:=4) (n:=1) (r:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1

open CountControls in
example : ∃ t, Valid t ∧ P1 t ∧ P2 t ∧ P3 t ∧ P4 t ∧ P5 t ∧ ¬ OpenTop t := by
  simpa using independent true true true true true false

open CountControls in
example : ∃ t, Valid t ∧ P1 t ∧ P2 t ∧ ¬ P3 t ∧ P4 t ∧ P5 t ∧ OpenTop t := by
  simpa using independent true true false true true true
