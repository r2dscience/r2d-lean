# Proof guide

R²D Addenda 248 and 249 · December 30, 2026

## The chain of results

Start with a relation of permitted replacements. The first theorem in 248 allows us to pass between the classes and any nonempty families of realizations that preserve all permissions. Theorem 249.3 tests the classes for an order-four reversible update. Theorem 248.3 recognizes that update and its inverse as a compensating pair. Theorem 248.4 reads the effect of substitution on the pair. The resulting function equals the sign derived from the two selection counts in 247.

Three places to start in Lean are [Realizations.lean](R2D/Realizations.lean), [Renewal.lean](R2D/Renewal.lean) and [Bridge.lean](R2D/Bridge.lean). The last contains `R2D.Bridge.arithmetic_of_separation`. Its inputs are a finite cover of possible cases, existence of a successor for each case, and a two-step path whose endpoints remain distinct under the four-step test. Its conclusion includes the reversible action, the compensating pair, complete multiplicativity, equality to χ₄ at all natural indices and the Gaussian integer power identity for all odd exponents.

All names below omit the common `R2D.` prefix. Use the [declaration index](THEOREMS.md) for exact source lines.

## Addendum 248

| Result | Lean declarations | Scope |
|---|---|---|
| 248.1, eq. (248.1) | `Realizations.shared_successor`, `same_fibre`, `descend`, `unique_reading`, `liftAction`, `inverse_invariant`, `exact_four_invariant` | Each class has a successor. The projection is onto. Every pair above an allowed class transition is allowed. Neither finiteness nor equal numbers of options per class enter the proof. |
| Limit of 248.1 | `Realizations.restrict_edges_changes_answer` | With all transitions on four cases there is no order-four reading. Restriction to the paired cycle admits one on those same cases. |
| 248.2, eq. (248.2) | `Passages.join_congr`, `subst_congr`, `classes_join_assoc`, `classes_join_comm`, `classes_scale_assoc`, `classes_scale_comm`, `classes_distribute` | Equality in every prefix and suffix test on words of one repeatable mark. Joining and substitution descend to the quotient. |
| Numerical projection | `Passages.length_join`, `length_subst`, `atStep_add`, `atStep_mul` | Length is taken on a representative word. It need not be well defined on its class. |
| 248.3, eq. (248.3) | `Compensation.inverse_distinction`, `pair_iff_order_four`, `Pair.distinguish`, `Pair.table`, `Pair.powers_equal` | Composition has an identity and is associative. The two changes undo one another, differ individually and have equal squares. Commutativity of all changes is unnecessary. |
| 248.4, eq. (248.4) | `Compensation.Pair.power_substitution`, `Pair.substitution_cases`, `sign_scale`, `Pair.orientation_power`, `Pair.orientation_mul`, `Pair.generator_independence` | Both images are classified together. Preserve, exchange and merge give +1, −1 and 0. The multiplication law includes zero and noncoprime factors. |
| Four positions, three signs | `Selections.next_two_answers`, `paired_difference`, `paired_advance` | Two successive signs distinguish precisely the four residues. The change of the second bit in the paired model equals χ₄. |
| 248.5, eq. (248.5) | `Selections.pair_formula`, `pair_parity`, `selection_binomial`, `selection_equals_orientation` | Recursive unordered-pair count and the exact natural and integer formulas. Interpreting the counts as freely selectable labeled motors requires the selection model. |
| Fourth roots, eq. (248.6) | `Compensation.z_join`, `z_power`, `odd_power_involution`, `odd_power_i`, `Pair.odd_power_read` | The four roots are exact pairs of integers with Gaussian multiplication. The power identity holds for every odd exponent. |
| 248.6, eqs. (248.7)–(248.8) | `Passages.finite_reversible_period`, `period_iff_mod`, `inverse_at_last`, `distinct_inverse_iff`, `PrimeAction.prime_action_iff`, `Bridge.prime_moves_iff` | Finite cover and cancellation give the period. The prime test uses an elementary primality predicate and a prime divisor of the predecessor of the period. The general complex harmonic in (248.8) is interpreted classically. |
| §248.8 | `Selections.independent_no_pair`, `Compensation.conjugation_obstruction`, `Pair.no_commutative_extension` | Independent binary exchanges cannot supply the pair. Conjugate elements agree in every multiplicative reading into a commutative target. |

## Addendum 249

| Result | Lean declarations | Scope |
|---|---|---|
| §249.1 and 249.1 | `Direction.required_iff_no_reciprocal`, `passage_monotone`, `strict_no_return`, `closed_passage_constant`, `no_inverse_at_strict_step` | A fixed natural-valued background is nondecreasing on every allowed step. A strict increase excludes any return restoring that background. The test for required growth takes a nonempty successful family. |
| Converse and retained answers | `Direction.no_return_without_rise`, `no_return_in_faithful_read`, `lifted_strict`, `independent_two`, `carry_four`, `carry_not_two`, `carry_with_constant_background` | An absent return need not imply growth. An update on other marks can be combined with doubling. |
| 249.2, eq. (249.3) | `Renewal.finest_compatible`, `finest_refines`, `finest_respects_reading`, `onClasses`, `canonical`, `update_unique` | The intersection is defined for every relation. Finiteness and totality supply a permutation of its classes. The construction uses classical choice. |
| Corollary 249.1 | `Renewal.inverse_test`, `distinct_inverse_iff` | Two steps detect whether the forward and inverse maps differ on some attained answer. |
| 249.3, eqs. (249.5)–(249.6) | `Renewal.finestFour_compatible`, `finestFour_closes`, `finestFour_refines`, `exact_four_iff`, `Bridge.fromAction`, `arithmetic_of_separation` | Every four-step path must close in the tested quotient. Some two-step path must still change its class. No occupied trajectory is supplied. |
| Enlarged renewal, eq. (249.7) | `Direction.reconstruct_renew`, `renew_reconstruct`, `renewal_doubles`, `renewal_no_undo`, `Bridge.report_of_advance`, `all_branches` | The saved word is held in reverse order in Lean. Restoring the extended input from the output and permitting that inverse as a forward step are separate conditions. |
| 249.4 | `Renewal.two_steps_iff`, `finest_renewal`, `only_two_partitions`, `partitions_distinct`, `renewal_action_trivial`, `renewal_no_exact_four`, `Bridge.doubling_with_fixed_answer` | On the retained triple, both fresh inputs must act by the same update. Only the constant partition and the partition by the unchanged mark survive. Both updates are stationary. |
| Control in §249.7 | `Bridge.paired_exact`, `paired_separation` | The two lowest paired marks admit the four-position reading at constant background. |

## Independent finite checks

[partitions.py](checks/partitions.py) generates restricted growth strings to examine all 4,140 partitions of the eight triples. For each one, the induced operation must be single-valued and injective. Finite totality then gives a permutation. This is separate from the proof in Lean, which classifies every permissible equivalence directly using two-step reachability.

The same script compares repeated compulsory class mergers with the intersection of all qualifying partitions on the renewal and on cycles of lengths 3, 4, 6 and 8. These five checks illustrate the construction. The general proof uses the intersection in Lean. See [partitions.txt](records/partitions.txt).

## What is supplied from outside the formalization

- The interpretation of the integer sign as a sine at integer quarter turns uses the usual complex exponential. The identification of the prime power action with arithmetic Frobenius on roots of unity uses [Sutherland's cyclotomic calculation](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2). At conductor four, the Frobenius statement excludes the prime two.
- For extension to an ambient finite group, the converse using its abelianization invokes [Conrad's character extension theorem, Theorem 3.3](https://kconrad.math.uconn.edu/blurbs/grouptheory/charthyshort.pdf#page=6). The conjugation obstruction is formalized directly.
- The physical interpretation uses the comparison specified in each example. In particular, [Part I, Postulate 5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L5101-L5144) supplies the identification of logarithmic count ratios. Lean works with the resulting monotonicity assumption. It does not infer the Second Law from a finite graph.
- The order-four criterion identifies one cyclotomic case. A universal assertion that every enclosure realizes this criterion or that the full Langlands correspondence follows from the two R²D principles would require a separate argument.

