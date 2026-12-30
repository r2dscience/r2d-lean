# Guide to the formal results

The [theorem index](THEOREMS.md) links every named proof to its declaration. Each paper has a separate namespace of the form `R2D.Addendum251`. The modules import Lean's standard library. A reader can inspect a result in isolation, including every hypothesis needed to apply it.

The strongest claim about priority is in [Addendum 258](R2D/Addendum258.lean). A partition into equal classes supplies the finite reference under the chart rules. In an interior digit chart, the reference together with the permutation action determines exactly the same partition. The distinction is between knowing the **sizes** of the classes and knowing **which positions belong together**. This result concerns a particular family of inputs in the [absolute shtuka specification](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean). The formal project does not import that file or assert existence of the full system.

## 251 · Return counts and the common classification

In [Addendum251.lean](R2D/Addendum251.lean), `class_power`, `return_identity` and `return_tower` give the iterated action and the diagonal calculation in Theorem 251.1. The theorem `same_factor_iff` proves that two sequences obeying the coefficient recurrence agree on the factor side exactly when they agree on the return side. The paper derives that recurrence from the logarithmic derivative.

The most direct obstruction is `no_simultaneous_action`. It takes the rank, fifth-power identities and two trace values and excludes a single realization on finite fibers. The proofs `quintic_at_2` and `quintic_at_89` check the reductions. The proofs `signed_completion` and `forces_five_pairs` give the completed count and the restriction on fiber sizes. The passage to complex characters, the inverse criterion in Proposition 251.3, the general symmetric group argument and the cited Galois and automorphy results are in the paper.

## 252 · Reversible realizations and arithmetic choice

In [Addendum252.lean](R2D/Addendum252.lean), start with `reversible` and `matrix_unit`. The constructions `finite_program` and `binary_realization` realize twice an arbitrary integer matrix by reversible updates and allow a power of two for the list length. The finite examples use `two_lists`, `fourth_power`, `prime_step` and `distinct_readings`.

The field arguments and the reduction to twists in Theorems 252.2–3 are in the paper. After that reduction, `lift_classes` and `both_classes` verify the two orbits. The proof `inverse_cost` isolates the isometry calculation used in Proposition 252.4. The comparison of the external vector tests and their hypotheses is given in §252.6.

## 253 · Chart geometry and the height obstruction

In [Addendum253.lean](R2D/Addendum253.lean), `score_moments`, `pair_injective`, `pair_surjective`, `forced_equality` and `event_lattice` cover discrete calculations behind the chart example. The paper supplies the probability argument and the construction for general primes.

For Theorem 253.3, inspect `Background` and the inductive type `Generated`. Given the height and closure laws, `neutral` proves by induction that generated cuts have height zero. Given in addition invariance of intersection rank under reduction on neutral pairs, `reduction_test` excludes a second generated cut when the intersection rank changes. These assumptions describe the ambient geometry.

## 254 · The cost of resolving a distinction

In [Addendum254.lean](R2D/Addendum254.lean), `integral_intersection`, `intersection_count` and `prime_three_tower` reduce the common records to a finite congruence and count them. The proofs `fractional_kernel` and `depth_from_digits` connect the digit shift to the distance formula. The proofs `cost_optimum`, `cost_vanishes`, `fixed_depth_recovers` and `fixed_stage_blind` check the quantitative behavior with denominators cleared.

The manuscript derives the graph determinant, lattice comparison, logarithmic units and extension to continuous depths. The application in §254.5 separately assumes a translation action, a height bound and a local congruence bound. The integer example alone does not supply these data for the absolute system.

## 255 · Height from joining sections

In [Addendum255.lean](R2D/Addendum255.lean), `joint_identity` cancels the linear rank term and `joint_limit` proves convergence as both widths grow. The model `PenaltyModel` supplies a stronger route. It specifies the infimum problem, approximate competitors, a comparison at the original cut, lower semicontinuity and growth of the penalty at each positive loss. The proofs `penalty_mono`, `penalty_limit` and `gain_from_penalty` derive convergence from these inputs. The paper identifies the proposed section ranks with that variational problem and proves monotonicity from convexity.

For the independent polynomial construction, [§§255.5–6](pdf/R2D-Addendum-255.pdf) give the basis and window arguments. Given the resulting finite list of delays, `optimizer_bound`, `optimizer_exists`, `gain_exact`, `gain_mono`, `refine_gain` and `fresh_projection` check the profile, its refinement and the projection bound. Compare `joining_ratio` with `constant_graph`. A size restriction on the two integer coordinates produces a carry gain. A constant section in the other boundary condition has zero gain.

## 256 · Equal replacement intervals

In [Addendum256.lean](R2D/Addendum256.lean), `Scale.uniform_iff_product` relates equality of intervals to multiplication of ranks. Under local survival, `Scale.repeated_excess` propagates a surplus, `Scale.certify_interval` gives the finite test and `Scale.one_reference` uses exact recovery at arbitrarily large powers. Compare `odd_survives`, `odd_failure` and `odd_powers` for the counterexample.

The manuscript converts these bounds into the asymptotic criterion. It also supplies the density argument underlying `Scale.PowerCutsSeparate`, an explicit hypothesis of `Scale.binary_ternary`. The interpretation of equal counts as exchanges between finite blocks is in the paper.

## 257 · Reciprocal comparison and calibration

In [Addendum257.lean](R2D/Addendum257.lean), read the order and algebra assumptions in `Axis`. The proof `recover_ratio` recovers the ratio using the endpoints of a symmetric trial set. The proofs `balance_factor`, `balance_square`, `common_rescale` and `marked_exchange` distinguish the balancing factor from a calibrated reading.

The proofs `count_formula` and `reverse_formula` count finite lists for the interval family in §257. The proofs `count_identity` and `directed_limit` give its error and arbitrary-precision estimate. The density argument, construction of an open success set, Riemann-sum argument for general windows and real-variable estimates are in the paper. The arithmetic applications require the bounds stated there.

## 258 · Recovery of the finite reference

In [Addendum258.lean](R2D/Addendum258.lean), four steps separate the construction from the converse.

1. `reassemble`, `split_block`, `digit_box`, `next_class` and `saturated` verify the quotient and remainder computations. The proof `threshold_independence` shows that changing a within-class enumeration preserves the three threshold relations. The chart congruence rule then gives equality of flags.
2. The structure `ProductChart` records the action, the flag and congruence. Given a covering list of the finite product and one permutation moving the flag, `recovery` identifies membership in a common row with invariance under a single exchange. The proofs `generate`, `align_rows` and `spread_cross` establish the finite group argument.
3. The proof `digit_recovery` needs a difference of meet ranks. The proof `reference_recovery` derives that difference via `support_gap` from the rank identities, event laws and positive mass on a separating region. Section 258.5 establishes positive mass using the independent Gaussian digits. The proof `four_positions` gives a separate finite realization by relations.
4. The proofs `stabilizer` and `orbit_faithful` establish Corollary 258.4. Two relabelings agree as flags precisely when they induce the same partition. The paper combines this with the hierarchy of digit partitions and the known endpoint sizes.

The exchange test in the digit application requires an interior depth. At the singleton endpoint a swap permutes whole classes and preserves the flag. Applying the interior test there would misidentify the classes. The hierarchy argument uses the endpoint sizes directly.

## Reading the audit

The [audit output](verification/axioms.txt) records Lean's dependencies for all 206 named theorems and supporting lemmas. The allowed logical axioms are `propext`, `Quot.sound` and `Classical.choice`. No additional axioms or proof placeholders occur in the eight modules. The hypotheses of a conditional statement are arguments to that statement. They remain visible in the source even when the audit lists no axiom dependencies. The [finite examples](verification/examples.txt) provide independent checks on concrete instances.
