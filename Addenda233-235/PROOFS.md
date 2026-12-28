# A guide to the proofs

**Mathematics Before Occupancy · R²D Addenda 233–235 · December 28, 2026**

[Project](README.md) · [Linked theorem index](THEOREMS.md) · [Verification record](verification/clean-run.txt)

The manuscript numbers refer to results. The accompanying files contain the definitions, intermediate lemmas and theorems used to establish them. The final module connects all three manuscripts. Named declarations can be located by suffix in `verification/theorems.csv`. That file records 250 explicit theorem declarations. The separate audit counts 534 after including generated declarations and structure projections classified as theorems.

## 233 · Mathematics Before Occupancy

The two source modules use namespace `R2D.A233`.

| Passage | Module and principal declarations | Scope |
|---|---|---|
| 233.1 | Priority · `fibre`, `reindex`, `total_by_parts`, `before_occupancy`, `occurrence` | A list enumerates the native possibilities. A duplicate-free enumeration gives ordinary fibre cardinality. Repeated entries in a history count repeated occurrences. |
| 233.2 | Priority · `overlap_criterion`, `refinement`, `postprocessing` | Arbitrary relation between candidates and observations. A decoder is defined on supported records only. |
| 233.3 | Priority · `Four.family`, `Four.arbitrary_history`, `Four.cannot_infer`, `Four.triple_recovers`, `Four.recovered_weight` | All natural solutions of the four equal pair equations. Two explicit opposite enclosures admit every visit order with the shared mark. The triple test recovers their orientation. |
| 233.4 | Priority · `Marks.relative`, `Marks.no_absolute_colour`, `Marks.closes_iff`, `Marks.cancellation`, `Marks.whole_only` | Simultaneous Boolean reversal and the three-edge lift problem. |
| 233.5 | Replacement · `binary_obstruction`, `same_obstruction`, `obstruction_zero`, `least_cost`, `first_full_return` | The abstract cancellation takes the lift criterion and linearity as hypotheses. The first return uses one toggle per site in a specified order. |
| 233.6 | Priority · `prefix_stability`, `nested_replacement`. Replacement · `path_balance`, `path_minimum`, `Tree.depth_count`, `Tree.merges_count`, `Tree.common_not_automatic` | Closure under composite tests. Each transition balances permitted pairs, gains and losses. Full binary trees require a common depth for the doubling formula. |
| 233.7 | Priority · `Balanced.same_support`, `Balanced.opposite_majorities` | Kernel reduction on two finite lists. Unused binary marks retain both values. |
| 233.8 | Replacement · `carries_trans`, `common_refinement`, `strict_iff` | Logical dependence of readings and a witness for strictness. This supplies no physical clock or empirical premise. |

## 234 · Physical Realization Is Constrained by Mathematical Compatibility

The module `Realization` uses namespace `R2D.A234`. Histories, states, protocols and answers are arbitrary types. A decoder receives an attained state and a protocol. A hypothetical state outside the range need never be assigned an outcome.

| Passage | Principal declarations | Scope |
|---|---|---|
| 234.1 | `decoder_iff`, `forced_distinction`, `recoding`, `redundant_coordinate`, `matched_preparations`, `additional_distinction` | Exact sufficiency, what a matched counterexample excludes and the necessity of a new distinction. |
| 234.2–3 | `common_prediction_iff`, `matched_error_bound`, `near_match` | Closed intervals in integer units. The near-match result assumes a bound on the separation of predictions. Evidence for that bound, matching and statistical uncertainty must come from the application. |
| 234.4 | `profile_is_sufficient`, `unique_row_map`, `row_idempotence`, `finite_capacity` | A numbering of the attained rows and unrestricted state assignments yield the sharp capacity criterion. |
| 234.4–5 | `Three.two_passes`, `Three.repeated_closure`, `Three.existence_minimum`, `Three.displacement_minimum`, `Three.parity_minimum`, `Three.joint_minimum` | The transfer model uses displacement mod 3 and four even parity patterns. A blank step is allowed in the two-step reachability statement. |
| 234.6 | `Three.stable_split`, `Three.four_classifications`, `Three.stable_examples`, `Three.common_constant` | Every classification preserved by common joining and rotation on the twelve records. The classification claim concerns this finite domain. |

## 235 · Prime Recurrence and the Elementary Multiplicity of Replacement

The source namespace is `R2D.A235`. A sequence on natural indices represents the cycle. The block equations imply periodicity. The shift convention is $(Sx)_i=x_{i+1}$. In some declarations the exponent is written $k+1$ so the Lean variable $k$ may start at zero.

| Passage | Module and principal declarations | Scope |
|---|---|---|
| 235.1 | Joining · `Join.translate`, `Join.add_rows`, `Join.neg_rows`, `Join.row_iff_period`, `Join.period_group` | Abelian net changes, arbitrary terminal answer, all group elements admitted as endings. |
| 235.2 | Joining · `Join.independent_iff`, `Join.strict_example`. AllFolds · `Bridge.delta_iff`, `Bridge.class_iff_moment` | Separates a simultaneous turn from independent turning. For all proper divisor readings, the modular position sum classifies the quotient. |
| 235.3 | PrimeWeight · `Weight.preserves_iff_extensions_at_every_mark`, `Weight.h_is_joint_ratio`, `Weight.h_gt_one_iff`. AllFolds · `Bridge.class_iff_extension` | Exactly one quotient class for each feasible extension displacement. The prime-power and mixed cases include explicit two-sided numberings. |
| 235.4 | Minimum · `Minimum.moved_bound`, `Minimum.minimum_exact`, `Minimum.minimum_unique` | Common additions and common rotations preserve equality. Nonconstancy is explicit. No assumption that the labels themselves form a group. |
| 235.5 | Recurrence · `sameRow_iff`, `capacity_iff`, `child_parent`, `child_cover`, `child_separated`, `three_place_depth`, `two_place_identity`. AllFolds · `Bridge.mixed_all_depths` | Arbitrary finite depth. Parent classes split into exactly $p$ child classes. Mixed lengths have one class at every depth. |
| 235.6 | Recurrence · `Hidden.moment_eq`, `split_digit`, `digit_unique`, `normal_form`, `unique_normal_form`. AllFolds · `Bridge.prime_all_iff`, `Bridge.prime_all_normal_form` | The one-block proof works for any positive block dimensions. The largest proper divisor suffices on a prime power. A word is encoded as an integer less than $p^r$. |
| 235.7–8 | PrimeWeight · `Weight.rowNumbering`. AllFolds · `Bridge.rowClassNumbering` | A product of $a$ independent copies has $h(n)^a$ choices. Taking logarithms and applying the analytic identity are steps in the text. The spectral approximations are in Python. |

## The result shared by all three

In `Synthesis.lean`, namespace `R2D.Synthesis`, the following declarations import the other proofs and connect their domains.

- `overlap_realization` equates the overlap criterion with physical state sufficiency when the candidate is a history and its observation is the recorded state.
- `carries_realization` and `failure_iff` turn the dependence relation into an exact criterion and give the common ending that witnesses failure.
- `common_rows` exhibits the same required row as the reading of two sufficient carriers.
- `passage_rows` identifies the required responses on the subtype of hidden changes with the equivalence relation used to count classes.
- `realized_capacity` and `undersized_collision` prove that a decoder on $N$ states exists exactly when $p^r\le N$ for the stated block test. Every undersized encoding must merge a pair separated by an actual permitted ending.

## Limits and independent checks

The Lean package assumes no claim about a physical substance. The assertions that a system realizes the designated responses, and that this is the organizing order of nature, are scientific interpretations. The package does not formalize the cited sheaf construction, real analysis of the explicit formula, an external number-theoretic conjecture or experimental data.

The exact matrix script uses the opposite cyclic shift. Reversing the shift multiplies the difference operator by the invertible operator $-S^{-1}$. Its images at every depth are unchanged. The numerical pipeline evaluates the smooth window using positive ordinate data, then compares with exact indices. The five original pairs and the eleven integer ratios have different window widths and separate logs. Neither finite sum bounds the remaining terms.
