import R2DProofs

/-! Application checks. These examples are separate from the audited library. -/
set_option autoImplicit false
noncomputable section
open R2D.Proofs R2D.PartI R2D.PartI.Carry

example (l : Bool) (e : Bool) :
    Nat.card {x : RecursivePairs.Level 10 // RecursivePairs.top l 10 x = e} = 1024 :=
  RecursivePairs.multiplicity l 10 e

example (l : Bool) : ¬ Determines (RecursivePairs.top l 10) id :=
  RecursivePairs.path_lost l 9

example : Determines (RecursivePairs.top true 10) Prod.fst ∧
    Determines Prod.fst (RecursivePairs.top true 10) :=
  ⟨(RecursivePairs.both_directions true 9).1.mpr rfl,
   (RecursivePairs.both_directions true 9).2.mpr rfl⟩

example : ¬ Determines (RecursivePairs.top false 10) Prod.fst ∧
    ¬ Determines Prod.fst (RecursivePairs.top false 10) := RecursivePairs.free 9

example (l : Bool) (read : Bool → ℕ) :
    Inherited.Preserves (RecursivePairs.top l 10) read :=
  MultiplicityTest.same_ratios l 10 ℕ read

example : MetricRead.OnlyFirst 2 1024 1 :=
  (MetricRead.first_iff (by decide) (by decide) (by decide)).mpr (by decide)

example (l : Bool) :
    Determines (NoReference.read l 10 2 1024 1) (RecursivePairs.top l 10) ↔ l = true :=
  (NoReference.distinguish l 9 (b := 2) (d := 1024) (r := 1)
    ((MetricRead.first_iff (by decide) (by decide) (by decide)).mpr (by decide))).2

example (l : Bool) :
    Determines (NoReference.read l 10 2 1 1024) Prod.fst ↔ l = true :=
  (NoReference.recur l 9 (b := 2) (d := 1) (r := 1024)
    ((MetricRead.first_iff (by decide) (by decide) (by decide)).mpr (by decide))).2

example : ¬ Determines (PairedCarry.quant false) PairedCarry.a :=
  fun h => Bool.false_ne_true ((PairedCarry.quantum false).mp h)

example : Determines (PairedCarry.grav true) PairedCarry.occ :=
  (PairedCarry.gravity true).mpr rfl

example : PairedCarry.ways (PairedCarry.whole true) (false,false,false) = 4 ∧
    PairedCarry.ways (PairedCarry.whole false) (false,false,false) = 2 :=
  PairedCarry.triples false false false

example : (HorizonRecovery.view (PairedCarry.ref false) PairedCarry.axes
    Horizons.wide Horizons.unit 2).distinctionHorizon (Horizons.H 2 1) :=
  (HorizonRecovery.doubling (by decide : 0 < 2) false).1.mpr rfl

example : ¬ (HorizonRecovery.view (PairedCarry.ref true) PairedCarry.axes
    Horizons.unit Horizons.wide 2).recurrenceHorizon (Horizons.H 1 2) :=
  fun h => (by decide : true ≠ false) ((HorizonRecovery.doubling (by decide : 0 < 2) true).2.mp h)

example : Determines (fun _ : CountRecovery.Completion 2 4 => 4) Subtype.val :=
  (CountRecovery.sharp (by decide) (by decide : 2 < 4)).mpr (by decide)

example : ¬ Determines (fun _ : CountRecovery.Completion 2 5 => 5) Subtype.val :=
  fun h => (by decide : ¬ (5 : ℕ) ≤ 2*2)
    ((CountRecovery.sharp (by decide) (by decide : 2 < 5)).mp h)

example : Determines (fun i : ℕ => 10*i) id :=
  (CountRecovery.fixed _ _ (by decide : 0 < 10) (fun _ => rfl)).1

example : ¬ StableTarget.Fits (Finish.lamp 12) 12 12 :=
  fun h => Nat.lt_irrefl _ ((StableTarget.separates_end _
    (Finish.lamp_fails 12 (by decide)).1).mp h)

example : StableTarget.Fits (Finish.lamp 12) 12 13 :=
  (StableTarget.separates_end _ (Finish.lamp_fails 12 (by decide)).1).mpr (by decide)

example : StableTarget.Fits (fun n => n % 2) 1024 2 :=
  StableTarget.parity 1024

example (q : ℕ → Fin 3) (hq : Finish.Stable q 3) :
    ∃ i, i < 3 ∧ q i = q 3 :=
  StableTarget.terminal_pair (L := 5) (s := 2) (b := 2)
    ⟨by decide, fun i hi => by omega⟩ (by decide) q hq

example : ¬ Determines (fun x n => CountedContext.answer FiniteCycles.read FiniteCycles.E n x)
    (fun x => x.2) := PersistentLoss.moving_pairs.2.2

example : ¬ Determines
    (ReplacementChains.record (ReplacementChains.sameTuple
      (D := ReplacementChains.Pairs.free))) ReplacementChains.Pairs.seen :=
  ReplacementChains.Pairs.free_loss

example : JointSupport.width (fun x : Bool => x) id true ≤ 1 :=
  (JointSupport.singleton id id).mp ((determines_iff _ _).mpr fun _ _ h => h) true

example (s u : Fin 6 → Bool)
    (h : ∀ x, fiberCount s x = 3) (k : fiberCount u false = 2) (m : fiberCount u true = 4) :
    ¬ Determines s u ∧ ¬ Determines u s := MultiplicityTest.six s u h k m

/-! Substitution examples. Applications at an actual finite scale and
over a family of named continuations. -/
namespace SubstitutionChecks
open R2D.Proofs.ThreeLevels R2D.Proofs.PairIntervals R2D.Proofs.BridgeObserver
open R2D.Proofs.OppositeLimits R2D.Proofs.AdmittedCounts

example : table false = table true ∧ gap false = 3 ∧ gap true = 4 :=
  ⟨table_same,gap_false,gap_true⟩
example : triple false = 1 ∧ triple true = 0 := triple_counts

example : interval 1 false = 3 ∧ interval 1 true = 4 := by
  norm_num [interval,gap_false,gap_true]
example : outerRatio 2 false = 1/6 ∧ outerRatio 2 true = 1/8 := by
  norm_num [outerRatio,outer,cuts,middle]
example : innerRatio 2 = 1/2 := by norm_num [innerRatio,middle,localCount]

example : allowed 1 2 24 false ∧ allowed 1 2 24 true :=
  (both (by decide) (by decide) (by norm_num)).mpr (by decide)
example : ¬ (allowed 1 2 18 false ∧ allowed 1 2 18 true) := by
  rw [both (by decide) (by decide) (by norm_num)]
  decide
example (e : ℕ) (he : 0 < e) :
    OuterComparison.span 1 (interval 1 false) (innerRatio 2) ((e:ℝ)/middle 2) = (2:ℝ)^2 ↔
      e = 4 := selected (by decide) he (by norm_num) false
example (e : ℕ) (he : 0 < e) :
    OuterComparison.span 1 (interval 1 true) (innerRatio 2) ((e:ℝ)/middle 2) = (2:ℝ)^2 ↔
      e = 3 := selected (by decide) he (by norm_num) true
example (i : Bool) : totalRatio 1 2 i i = (2:ℝ)^2 :=
  (linked_iff (by decide) (by norm_num) i i).mpr rfl
example : totalRatio 1 2 true false = 3 ∧ totalRatio 1 2 false true = 16/3 := by
  norm_num [total_eq (by decide : 0 < 2) (by norm_num : (0:ℝ) < 1),gap_false,gap_true]
example : innerH 1 false 2 ≠ innerH 1 true 2 ∧ outerH 1 false 2 ≠ outerH 1 true 2 :=
  hidden_side (by norm_num) (by decide)
example (g : Bool) (n : ℕ) (hn : 0 < n) : outerH 1 g n - innerH 1 g n = Real.log ((n:ℝ)^2) :=
  common_span (by norm_num) hn g
example (i : Bool) : (1:ℝ) * middle 2 = constraint 2 i * 1 * outer 2 i :=
  (weighted (by decide) 1 i).2.1
example : (1:ℝ) = ResponseProbe.directed (6*1) (outerRatio 2 false) :=
  (directed_unique (by decide) (by norm_num) _ _).mpr (by norm_num [constraint,gap_false])

/-- Two public profiles. Neither surviving reading is constant across them. -/
def demo : Menu Bool ℕ where
  size p := if p then 3 else 2
  scale p := if p then 2 else 1
  size_pos p := by cases p <;> decide
  scale_pos p := by cases p <;> norm_num
  F d := Nat.succ^[d]
  comp := CutInvariant.local_steps _
  start _ := 0

def actions : JointContinuations.Ways Bool Bool Bool :=
  JointContinuations.route (fun a p z => if (a != p) == z then 2 else 1)
    (fun a x z => if a == z then !x.2 else x.2)

example : innerRatio (demo.size false) ≠ innerRatio (demo.size true) := by
  norm_num [demo,innerRatio,middle,localCount]
example : demo.scale false ≠ demo.scale true := by norm_num [demo]
example : JointContinuations.Balanced actions := JointContinuations.routed _ _
example (p i : Bool) :
    (lower demo actions).recurrenceHorizon (innerH (demo.scale p) i) ∧
    (upper demo actions).distinctionHorizon (outerH (demo.scale p) i) :=
  paired demo actions p (JointContinuations.routed _ _) i
example : Determines (fun x : Bool × Bool => (x.1,triple x.2)) (sub demo) ∧
    Determines (fun x : Bool × Bool => (x.1,triple x.2)) (BridgeObserver.rec demo) :=
  three_sites demo
example : CutInvariant.run CutInvariant.marker (cuts 2 false) true ≠
    CutInvariant.run CutInvariant.marker (cuts 2 true) true := flag (by decide) _
example (q : Bool) : MetricRead.OnlyFirst 2 12 (gap q) ∧
    MetricRead.OnlyFirst 2 (gap q*12) 1 := trials (by decide) (by decide) q q
example : allowed 1 12 144 false ∧ allowed 1 12 144 true :=
  (both (by decide) (by decide) (by norm_num)).mpr (by decide)
example : outerRatio 12 false = 1/36 ∧ outerRatio 12 true = 1/48 := by
  norm_num [outerRatio,outer,cuts,middle]
end SubstitutionChecks
open R2D.Proofs.ResponseProbe R2D.PartI.Carry

example (a : ℝ) : ∀ t : ℝ, occupancy a (t*1) 2 = occupancy a (t*2) 1 :=
  occupancy_all_scales.mpr (by norm_num [retention])

example (a : ℝ) : occupancy a (1+1) 2 ≠ occupancy a (2+1) 1 := by
  intro e
  have h : occupancy a 1 2 = occupancy a 2 1 := by rw [fixed_offset]; norm_num [retention]
  have bad := (occupancy_after_add (s := 1) h).mp e
  norm_num at bad

example : ∀ t : ℝ, directed (t*3) (2/6) = directed (t*2) (3/6) :=
  directed_all_scales.mpr (by norm_num [directed])

example : directed (3+1) (2/6) ≠ directed (2+1) (3/6) := by norm_num [directed]

example {X : Type} (b c d : X → ℝ) :
    Determines (fun x => (occupancy (b x) (c x) (d x), occupancy (b x) (c x+1) (d x))) d :=
  occupancy_common (s := 1) (a := b) (k := c) one_ne_zero
    ((determines_iff _ _).mpr (fun _ _ h => congrArg Prod.fst h))
    ((determines_iff _ _).mpr (fun _ _ h => congrArg Prod.snd h))

example {X : Type} (B r : X → ℝ) :
    Determines (fun x => (directed (B x) (r x), directed (B x+1) (r x))) r :=
  directed_common (s := 1) (k := B) one_ne_zero
    ((determines_iff _ _).mpr (fun _ _ h => congrArg Prod.fst h))
    ((determines_iff _ _).mpr (fun _ _ h => congrArg Prod.snd h))

namespace WholeComparison
open R2D.Proofs.RepeatedBoundary R2D.Proofs.OppositeLimits SubstitutionChecks
example (p : Bool) :
    whole demo (fun _ => actions) (p,false) = whole demo (fun _ => actions) (p,true) :=
  (fixed_pair demo (fun _ => actions) (fun _ => JointContinuations.routed _ _) p).1

example (p i : Bool) :
    (lowerAll demo (fun _ => actions)).recurrenceHorizon (fun k => innerH (demo.scale p) i (k+2)) ∧
    (upperAll demo (fun _ => actions)).distinctionHorizon (fun k => outerH (demo.scale p) i (k+2)) :=
  through_all demo _ (fun _ => JointContinuations.routed _ _) p i

example : ThreeLevels.interval (Real.log 2) false + Real.log 2 = Real.log 16 := by
  rw [(log_offsets false).1,PairIntervals.gap_false]
  norm_num
end WholeComparison
