import R2DProofs

/-! Standalone applications. No test is used as a proof premise. -/
set_option autoImplicit false
noncomputable section
open R2D.Proofs R2D.PartI

-- At a fixed three-place comparison the third question can still split.
example : Exhaustion.Fresh (fun j (x : CarryCapacity.Joint 3) =>
    PeerTests.test j ⟨3,x⟩) id 2 := (PeerTests.horizon 3 2).mpr (by decide)

-- The fourth question cannot.
example : ¬ Exhaustion.Fresh (fun j (x : CarryCapacity.Joint 3) =>
    PeerTests.test j ⟨3,x⟩) id 3 := by rw [PeerTests.horizon]; decide

-- A genuinely different native domain, with the same two ways per label.
example : (NativeContexts.owner 8).theta = 512 ∧
    ∀ i, (NativeContexts.owner 8).W i = 2 :=
  ⟨NativeContexts.total 8, NativeContexts.native_count 8⟩

-- Every link occurs in an explicitly admitted larger complete record.
example : Function.Surjective (NativeContexts.link (n := 3) (N := 12) (by decide)) :=
  NativeContexts.covered _

-- A comparison must supply the additional context to support the split.
example (n : ℕ) (x y : NativeContexts.Domain n)
    (h : NativeContexts.before x = NativeContexts.before y) :
    NativeContexts.after x = NativeContexts.after y ↔ NativeContexts.context x =
    NativeContexts.context y := (NativeContexts.exact x y).trans (and_iff_right h)

-- Ten proper equal-branch refinements have 1024 attained classes.
example : Fintype.card (ConservedSplits.Word 10) = 1024 := ConservedSplits.word_count 10

-- Check the new general refinement against the actual four cycles.
example (n : ℕ) :
    CountedContext.Settled CycleCuts.cut (StableReading.extend CycleCuts.ways) n ↔ 2 ≤ n := by
  rw [CountedContext.Settled,CountedContext.partI,CountedContext.partI]
  exact CycleCuts.first_stable n

-- The earlier finite API also satisfies the new integral test.
example : ReplacementClosure.Adequate CycleCuts.cut (StableReading.extend CycleCuts.ways) :=
  ReplacementClosure.finite_domain _ _

-- A cycle of length 12 requires depth 10 if the period is specified.
example (n : ℕ) :
    (∀ x y : RepeatedMark.Cut FiniteCycles.Slot, x.1.width = 11 → y.1.width = 11 →
     FiniteCycles.atDepth n x y → CountedContext.Full FiniteCycles.read FiniteCycles.E x y) ↔
    10 ≤ n := by rw [FiniteCycles.fixed_period]; omega

-- Two marks resolve an individual position in the whole family.
example (a : Bool) : CompatibleLimits.Resolved FiniteCycles.read FiniteCycles.E 15
    (⟨11,3,by decide⟩,a) := IndividualCycles.two_marks (⟨11,3,by decide⟩,a)

-- Uniformity fails even though each position can be resolved.
example : ¬ ReplacementClosure.Adequate FiniteCycles.read FiniteCycles.E := by
  rw [ReplacementClosure.closure_iff _ _ FiniteCycles.finite_at_every_depth]
  exact fun k => IndividualCycles.fails k.2

-- Realizing every chain cannot substitute for individual resolution.
example : CompatibleLimits.Realizes AllPatterns.read AllPatterns.E ∧
    ¬ ReplacementClosure.Adequate AllPatterns.read AllPatterns.E := by
  rw [ReplacementClosure.closure_iff _ _ AllPatterns.finite]
  exact ⟨AllPatterns.complete,fun k => AllPatterns.fails k.1⟩

-- An already stable comparison stays stable under all allowed tests.
example {X : Type} (r : X → Bool) :
    CountedContext.Settled r (fun (_ : Unit) (f : X → ℕ) (x : X) => f x) 0 := by
  rw [CountedContext.complete_iff]
  funext x y
  exact propext ⟨(CountedContext.no_first_split r _).mp
    (fun _ _ h => h) x y,fun h => h 0⟩
