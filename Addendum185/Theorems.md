# Proofs by section

[Addendum 185](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html) · [Theorem index](Index.md) · [Verification record](Verification.txt)

These links refer to the supplied Lean source. Each line number uses this version of the file. The names in the last column are searchable in the [audit](audit.txt).

In §§185.5–185.7 the Lean variable `b` counts advances. The text counts positions including the origin, so `K = b + 1`. The letter `n` is a comparison depth. In `FiniteCycles`, a wheel of period twelve has `width = 11`. Depth ten includes the initial reading and ten advances.

| Addendum | Module | Named results |
|---|---|---|
| 185.1 | [Finish](R2DProofs/Finish.lean) | [`finish_iff`](R2DProofs/Finish.lean#L64), [`capacity`](R2DProofs/Finish.lean#L112), [`first_visit`](R2DProofs/Finish.lean#L128) |
| 185.1 | [Receiver](R2DProofs/Receiver.lean) | [`necessary`](R2DProofs/Receiver.lean#L24), [`fits_iff`](R2DProofs/Receiver.lean#L47), [`single_schedule`](R2DProofs/Receiver.lean#L33) |
| 185.2 | [CycleCuts](R2DProofs/CycleCuts.lean) | [`distinct_counts`](R2DProofs/CycleCuts.lean#L61), [`first_stable`](R2DProofs/CycleCuts.lean#L130) |
| 185.2 | [PeerTests](R2DProofs/PeerTests.lean) | [`peer_lost`](R2DProofs/PeerTests.lean#L80), [`fresh`](R2DProofs/PeerTests.lean#L120), [`retains`](R2DProofs/PeerTests.lean#L130), [`extension_iff`](R2DProofs/PeerTests.lean#L180) |
| 185.2 | [CountedContext](R2DProofs/CountedContext.lean) | [`partI`](R2DProofs/CountedContext.lean#L39), [`no_first_split`](R2DProofs/CountedContext.lean#L96), [`complete_iff`](R2DProofs/CountedContext.lean#L84) |
| 185.3 · (185.1) | [FixedRead](R2DProofs/FixedRead.lean) | [`support`](R2DProofs/FixedRead.lean#L116), [`le_theta`](R2DProofs/FixedRead.lean#L81) |
| 185.3 · Theorem 185.1 | [ConservedSplits](R2DProofs/ConservedSplits.lean) | [`split_bound`](R2DProofs/ConservedSplits.lean#L103), [`conserved_iff`](R2DProofs/ConservedSplits.lean#L159), [`exponential`](R2DProofs/ConservedSplits.lean#L168), [`finite_weights`](R2DProofs/ConservedSplits.lean#L222), [`no_conserved`](R2DProofs/ConservedSplits.lean#L243) |
| 185.3 | [NativeContexts](R2DProofs/NativeContexts.lean) | [`ratio`](R2DProofs/NativeContexts.lean#L47), [`exact`](R2DProofs/NativeContexts.lean#L66), [`chain_loss`](R2DProofs/NativeContexts.lean#L121) |
| 185.3 | [ReplacementClosure](R2DProofs/ReplacementClosure.lean) | [`native_weights`](R2DProofs/ReplacementClosure.lean#L69), [`finite_domain`](R2DProofs/ReplacementClosure.lean#L80) |
| 185.4 | [FiniteCycles](R2DProofs/FiniteCycles.lean) | [`fixed_period`](R2DProofs/FiniteCycles.lean#L139), [`new_pair`](R2DProofs/FiniteCycles.lean#L118), [`unending`](R2DProofs/FiniteCycles.lean#L160), [`finite_at_every_depth`](R2DProofs/FiniteCycles.lean#L167) |
| 185.4 | [IndividualCycles](R2DProofs/IndividualCycles.lean) | [`two_marks`](R2DProofs/IndividualCycles.lean#L19), [`individually`](R2DProofs/IndividualCycles.lean#L36), [`fails`](R2DProofs/IndividualCycles.lean#L58) |
| 185.4 | [AllPatterns](R2DProofs/AllPatterns.lean) | [`complete`](R2DProofs/AllPatterns.lean#L35), [`open_at`](R2DProofs/AllPatterns.lean#L41), [`fails`](R2DProofs/AllPatterns.lean#L51) |
| 185.4 · Theorem 185.2 | [CompatibleLimits](R2DProofs/CompatibleLimits.lean) | [`criterion`](R2DProofs/CompatibleLimits.lean#L103) |
| 185.4 | [ReplacementClosure](R2DProofs/ReplacementClosure.lean) | [`closure_iff`](R2DProofs/ReplacementClosure.lean#L56), [`counts_iff`](R2DProofs/ReplacementClosure.lean#L60) |
| 185.5 | [Readings](R2DPartI/Readings.lean) | [`imbalance_common_domain`](R2DPartI/Readings.lean#L228) |
| 185.5 · (185.3–4) | [Addendum185](R2DProofs/Addendum185.lean) | [`endpoints`](R2DProofs/Addendum185.lean#L22), [`reverse`](R2DProofs/Addendum185.lean#L36) |
| 185.5 · (185.5) | [Span](R2DProofs/Span.lean) | [`first_le`](R2DProofs/Span.lean#L29), [`compare_iff`](R2DProofs/Span.lean#L38), [`one_counter`](R2DProofs/Span.lean#L58) |
| 185.6 | [MetricRead](R2DProofs/MetricRead.lean) | [`axis`](R2DProofs/MetricRead.lean#L24), [`both_iff`](R2DProofs/MetricRead.lean#L28), [`first_iff`](R2DProofs/MetricRead.lean#L33) |
| 185.6 · Theorem 185.3 | [Addendum185](R2DProofs/Addendum185.lean) | [`fits`](R2DProofs/Addendum185.lean#L40), [`minimum`](R2DProofs/Addendum185.lean#L47), [`achieves`](R2DProofs/Addendum185.lean#L54), [`high`](R2DProofs/Addendum185.lean#L62), [`low`](R2DProofs/Addendum185.lean#L72) |
| 185.6 | [Relative](R2DProofs/Relative.lean) | [`growth`](R2DProofs/Relative.lean#L53), [`joint_stage_iff`](R2DProofs/Relative.lean#L121), [`thermal_iff`](R2DProofs/Relative.lean#L135) |
| 185.7 | [Uniform](R2DProofs/Uniform.lean) | [`universal_iff`](R2DProofs/Uniform.lean#L79), [`reverse_iff`](R2DProofs/Uniform.lean#L94) |
| 185.7 | [RefinementLimit](R2DProofs/RefinementLimit.lean) | [`conservation`](R2DProofs/RefinementLimit.lean#L75), [`deadline`](R2DProofs/RefinementLimit.lean#L96) |
| 185.7 · Theorem 185.4 | [Addendum185](R2DProofs/Addendum185.lean) | [`total_iff`](R2DProofs/Addendum185.lean#L90), [`two_sides`](R2DProofs/Addendum185.lean#L102), [`synthesis`](R2DProofs/Addendum185.lean#L113) |
| 185.8 · Theorem 185.5 | [Carry](R2DPartI/Carry.lean) | [`determines_iff`](R2DPartI/Carry.lean#L74) |
| 185.8 · Recorded pairs | [Recovery185](R2DProofs/Recovery185.lean) | [`same`](R2DProofs/Recovery185.lean#L19), [`only_d`](R2DProofs/Recovery185.lean#L28), [`only_r`](R2DProofs/Recovery185.lean#L33), [`recurrence_iff`](R2DProofs/Recovery185.lean#L38), [`distinction_iff`](R2DProofs/Recovery185.lean#L43), [`both`](R2DProofs/Recovery185.lean#L48) |
| 185.8 · Switch examples | [Recovery185](R2DProofs/Recovery185.lean) | [`square_d`](R2DProofs/Recovery185.lean#L55), [`square_r`](R2DProofs/Recovery185.lean#L62), [`diagonal`](R2DProofs/Recovery185.lean#L70), [`agreement`](R2DProofs/Recovery185.lean#L82) |
| 185.9 · Mathematical limits | [Relative](R2DProofs/Relative.lean) | [`gravitational_iff`](R2DProofs/Relative.lean#L84), [`quantum_iff`](R2DProofs/Relative.lean#L91) |
| 185.9 · Trial outcomes | [MetricRead](R2DProofs/MetricRead.lean) | [`gravitational`](R2DProofs/MetricRead.lean#L59), [`quantum`](R2DProofs/MetricRead.lean#L70), [`thermal`](R2DProofs/MetricRead.lean#L86), [`variable_capacity`](R2DProofs/MetricRead.lean#L99) |

## What each equivalence uses

Theorem 185.1 requires finite levels and a map onto the preceding level. For Theorem 185.2 each round uses all permitted counted comparisons for the fixed family. The two directions of Theorem 185.4 are separate equivalences with the same finite count condition. Theorem 185.5 is the classical negation of the recovery criterion on the readings that actually occur. The switch examples use binary answers.

The limiting instrument in Relative uses agreement eventually on a sequence of records. The trial statements in §185.6 describe what fits at every sufficiently late stage for each fixed allowance. A divergent contrast gives the stated one-sided behavior in both formulations. The proof names referring to physical horizons describe mathematical models. Section 185.9 supplies the interpretation.
