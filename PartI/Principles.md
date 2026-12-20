# From enclosing comparisons to the six realization postulates

Read [R2D-Realization-Principles.pdf](R2D-Realization-Principles.pdf) for the argument and numerical examples. This map identifies the additional assumptions used in each derivation. The mathematical reference is [Part I, A.4](https://github.com/r2dscience/r2d-canon-publication/blob/e52d5df5c6f0b84921f261bf993c107a41857d2b/canon/part-i.md#L4916-L5226). The symmetry, occupancy, background and hierarchy constructions are conditional models. Their physical identification is open.

## The reduction

An enclosing comparison specifies the alternatives, the admissible combinations and what each classification reads. Two repeated mathematical steps are enough for much of the quantitative work.

1. Pair the occurrences of alternatives using reversible changes of label that act on the realized positions. When every alternative can be exchanged with every other, all repetition counts agree. An exchange of possible labels alone says nothing about the realized positions.
2. Count a specified set of compatible records by two exhaustive classifications. Products require the displayed choices to be freely combinable. For additive readings, a difference that occurs once with each sign vanishes in the total.

These steps have different uses. The first controls the passage from possible counts to realized counts. The second relates readings after their domains have been specified. The structural identifications in the following table are substantive hypotheses. Fitting new sets or maps after observing a target ratio would have little explanatory value.

| Postulate | Independently specified inputs | Checked consequence and limit |
|---|---|---|
| P1 | A projection of actual positions to native alternatives with lifted transitive relabelings on each admitted return. Only finitely many blocks and cuts, with all continuation restrictions represented. | [RealizedSymmetry.resolved](R2DPartI/RealizedSymmetry.lean) gives uniform approximate P1 on sufficiently large records. [FiniteCuts.finite_iff](R2DPartI/FiniteCuts.lean) supplies a weaker exact criterion using aggregate return balance. Check existence of arbitrarily large records separately. |
| P2 | Each slot pairs an occurrence with an admitted extension of that alternative. Removing a productive restriction restores a specified number of independent choices per extension. | [RealizedSymmetry.joint_p1_p2](R2DPartI/RealizedSymmetry.lean) derives both laws under one common repetition symmetry. [Occupied.p2_iff](R2DPartI/Occupied.lean) gives the weaker criterion for a single comparison after calibration. |
| P3 | Two peers of size i+k share 2k tails. High counts central pairs and low counts ordered opposed pairs. Each pair has the same realized repetition factor. | [BinaryLegs.from_enclosing_P1](R2DPartI/BinaryLegs.lean) derives P3 from exact P1 at that comparison. The error theorem preserves the log tolerance. The total is forced within the stated two-peer family when both slices have positive support. |
| P4 | Local closures and enclosing occurrences group entries of a common recurrence comparison. Independent calibrations assign the two readings per entry, with any difference paired to cancel. Representative groups have common totals. | [RecurrenceMeasure.from_finite_exchange](R2DPartI/RecurrenceMeasure.lean) proves the weighted recurrence law. An arbitrary common table is equivalent to the desired result. Changing only the upper calibration can break the law. |
| P5 | Actual background counts independently use the opposed and central classes in reverse order, scaled by a possibly different positive copy factor. | [Background.paired_laws](R2DPartI/Background.lean) derives P3 and P5 in one construction. Equal records per formal joint pair on average are necessary and sufficient in the common-record model. Separate label coverage is insufficient. |
| P6 | A single finite comparison distinguishes all realized levels. A background determined by the upper state compares consecutive steps with one strict oriented loss and no opposite changes. | [Hierarchy.terminal](R2DPartI/Hierarchy.lean) gives endpoints and openness. The loss comparisons belong to subordinate closures read at the upper path. No closure of the upper path is assumed. [TerminalOrientation.opposite_records](R2DPartI/TerminalOrientation.lean) proves a direction-neutral reading cannot orient two admitted reversals. |

## The exact minimum in the extension model

Let the two nonempty classes have a total of n alternatives. A positive integer profile assigns repetitions to them. In each test, the enclosure chooses a positive number of admitted extensions for each alternative, keeping that repetition profile fixed. Compare the measured ratio of occupied slots with the ratio of admitted extension totals. Cross-multiplication is one homogeneous integer equation in the repetitions.

- [ExtensionTests.occupancy_iff](R2DPartI/ExtensionTests.lean) establishes the precise connection to P2 once P1, the slot correspondence and productive calibration hold.
- [ExtensionTests.universal_iff](R2DPartI/ExtensionTests.lean) proves the universal count prediction exactly when the repetition count is common to both classes. The all-single test supplies exact P1.
- [ExtensionTests.optimal](R2DPartI/Minimum.lean) constructs n − 1 positive tests, including the baseline. Each test beyond the baseline changes one extension count.
- [ExtensionTests.too_few](R2DPartI/Minimum.lean) and [RankTest.insufficient_tests](R2DPartI/RankTest.lean) show that every smaller fixed family admits a positive unequal solution. The proof uses integer elimination and a common positive shift.

The minimum concerns scalar tests fixed in advance. An independent P1 baseline leaves n − 2 further comparisons in this design. Constraints on the allowed repetitions, tests that change occurrences, nonlinear measurements, restricted access to extensions or measurement noise pose different problems. For a single fixed extension profile, unequal repetitions may work. No minimal axiomatization of all six postulates is asserted.

## Checks across postulates

- [WorkedCycle.coexistence](R2DPartI/WorkedCycle.lean) verifies one numerical comparison with exact P1 and P2 in each context, plus P3, P4 and P5. The two directional contexts have separate occupancy readings. The same local label can occur under changed enclosing conditions. This is a consistency demonstration for the specified data.
- [RecurrenceTests.fixed_return](R2DPartI/RecurrenceTests.lean) forces zero net asymmetry when the two readings are fixed functions of the local label all the way around a return. A nonzero P4 reading of that same sum requires changing this assumption. The module also proves the integer power criterion for calibrated logarithmic readings.
- [Background.integer_control](R2DPartI/Background.lean) requires H = 36t, L = 25t, before = 25s, after = 36s with t and s positive integers at i = k = 5. The two scales can differ. The example in WorkedCycle has a P4 background term of ln 2 and a P5 increment of ln 4.
- [TerminalOrientation.orientation_chain](R2DPartI/TerminalOrientation.lean) gives a sufficient sign propagation rule when positive recurrence and constraint factors are combined with explicit alignment. The rule goes beyond the canon's claim of causal priority. Each level may have its own asymmetry.

## What remains physical

A decisive application would identify a concrete enclosing comparison and determine its allowed replacements, actual occurrence positions, occupied slots, productive restrictions, background and recurrence readings independently of the five predicted equalities. A full derivation would also need a reason for the direction of the enclosing comparison. Reversal invariance rules out obtaining that choice from reversal-invariant counts while both reversals remain admissible. None of the arguments requires information or computation as a physical primitive.
