# Proof guide for R²D Addenda 239–241

**Josh E. Baker · December 28, 2026**

[Project](README.md) · [Linked theorem index](THEOREMS.md) · [Verification record](verification/clean-run.txt)

## The central test

Consider a family of admitted histories. The complete surviving observation is $Q$, the local closure count is $L>0$, and the directed enclosing count is $N$. The question is whether every pair with the same $Q$ also has the same $N/L$. This is a question of uniqueness on the attained records. A proof of uniqueness need not supply a feasible experimental procedure.

The most direct route through the formalization is [`whole_mean_readable_iff_rate`](lean/Passages.lean), which combines the counting argument in [ExactMean](lean/ExactMean.lean) with the observation criterion in [Readability](lean/Readability.lean). It works before any area scale has been assigned.

1. At step $i$, let $d_i/e_i$ be the mean size of the classes of continuation pairs. At common branching $p>0$ the step equation is $d_i W_{i+1}=e_i pW_i$. For an actual finite covering map, count the pairs with `fiber_total` in [Renewal](lean/Renewal.lean). One possible choice is $d_i=pW_i$ and $e_i=W_{i+1}$. The proof permits equivalent fractions.
2. Use `passage_product` to telescope. With $R=W_N/W_0$ the product $M$ of the step means is $p^N/R$. Every state count and denominator is positive. The step law is assumed to account for the entire change.
3. For two passages of positive lengths $n,m$, equality of geometric means is expressed by $M_1^m=M_2^n$. Cross multiplication eliminates all denominators. At the same $R\ne1$, cancelling $p^{nm}$ gives $R^n=R^m$, hence $n=m$. The converse also holds. `mean_iff_length` permits different starting counts.
4. Assume the full record determines $L$ and $R$, with $R\ne1$ throughout the family. A nonunit ratio already excludes a passage of length zero. By `same_local_iff` the two rates agree exactly when the numerators agree. Combining steps 1–3 with `rate_decoder_iff` proves the equivalence of readability in Theorem 241.4.

This argument makes no claim that a particular observation includes the required local tally or the starting reference. At $R=1$ every positive-length passage in this model has mean identification $p$. A common mean then gives no tally. If $p$ can change, its product enters the identity as well. These cases explain why the hypotheses matter.

## From the count to an area

The calibration in the manuscript uses $D=\ln R=\Delta\mathcal A_H/(4\ell_P^2)$. For $N>0$, write $v=N^{-1}\sum_i\ln\mu_i=\ln\bar\mu$ and $g=\ln p-v$. Then $D=Ng$ and $D/L=(N/L)g$. There are two independent ways to check the argument.

- [ExactMean](lean/ExactMean.lean) proves the cross-multiplied integer equivalence above. Interpreting equality of positive roots by raising to the common power $nm$ is the elementary real-number step in the manuscript.
- [Gains](lean/Gains.lean) proves the additive form. `Laws` states associativity, commutativity, the zero identity, cancellation and injectivity of positive integer scaling. `log_of_step` assumes additivity of a supplied logarithm on positive integer products. `telescope` and `passage` track a supplied average and endpoint change. `count_iff_mean` proves the pairwise equivalence. In [Passages](lean/Passages.lean), `mean_readable_iff_rate` converts the additive statement to a result about complete records.

The real logarithm, its injectivity, the existence of the real average, the horizon calibration and the physical choice of a replacement are separate inputs. No formal axiom declares a black-hole spectrum, equates a closure with an area jump or assigns a gravitational value to $\mu$.

## Addendum 241

| Text | Principal Lean results | Scope |
|---|---|---|
| 241.1 | `rate_decoder_iff`, `hidden_iff_no_decoder`, `hidden_iff_unequal` | An exact decoder on attained records exists precisely when there is no conflicting pair. Equal local counts reduce the test to unequal numerators. |
| 241.2 | `explicit_mean_one`, `observation_loses_rate`, `one_native_collision`, `common_lower`, `binary_no_growth` | A loss at the exterior observation can coexist with native mean one. A loss in the covering map itself costs at least one additional source. A uniform lower bound on every class gives the stronger bound. |
| 241.3 | `repeats_injective`, `fixed_gain_reads`, `no_common_mark` | A common nonzero gain with a readable accumulated change and readable $L$ determines the rate. The result includes signed gains. |
| 241.4 | `passage_product`, `same_ratio_iff`, `mean_iff_length`, `whole_mean_readable_iff_rate`, `mean_readable_iff_rate`, `zero_gain_iff` | The integer and additive versions are described above. |
| §241.6 | `once_pairs`, `left_fours`, `right_fours`, `two_step_histories`, `common_output`, `witness_hides`, `extra_mark_recovers` | Every final realization occurs in both schedules. Each is reached by two direct histories and sixteen two-stage histories. The observation omits the schedule. A retained Boolean identifying the intermediate visit suffices. |
| 241.5 | `strict_prefix_counter`, `repeated_tail`, `hidden_forces_repeat` | A common deterministic rule, readable origin, endpoint and denominator, and strict progression along each used prefix imply recovery. Only one transitive, irreflexive comparison is needed. |
| 241.6 | `width_bound`, `resolved_tick_counter`, `sharp_width`, `denominator_needed`, `origin_needed` | The formal width calculation uses signed integer ticks and a natural-number width. The manuscript gives the real signed version by subtraction. Width equal to one tick permits ambiguity in some records. |

The theorem numbers in the table refer to the numbered claims. The § symbol marks a section.

## Addendum 240

[Renewal](lean/Renewal.lean) and [Partitions](lean/Partitions.lean) use finite types and elementary natural-number arithmetic.

| Text | Principal Lean results | Scope |
|---|---|---|
| §240.1 | `ordered_count`, `ordered_distinct`, `ordered_exact`, `retained_total_stable`, `total_exact`, `distinct_totals` | Binary words and their totals. The return apparatus is one realization of these alternatives. |
| 240.1 | `fiber_total`, `fiber_lower`, `count_bound`, `same_mean_iff_same_gain`, `maximal_iff_separates`, `addBit_covers`, `addBit_gain_is_variable` | Counts are taken over all input pairs. Recovery at maximal gain requires coverage of the receiving class. |
| 240.2 | `profiles_count`, `profile_correct`, `covers_profiles`, `profiles_distinct`, `totals_bound`, `totals_subexponential`, `no_fixed_increase` | Code parameter $p$ means $p+1$ outcome types in this section of Renewal. The formal bound is $W^s<2^n$ whenever $2^{2ps+2}\le n+1$. For every fixed positive $s$, this yields $\ln W/n<\ln 2/s$ for sufficiently large $n$ when $W>0$. The real limit is drawn in the text. |
| (240.4) | `many_same_profile` | Select one supporting word for each receiving identity. Index its totals profile in a list of size $B$. Some index is used by at least $W/B$ identities, expressed by cross multiplication. |
| 240.3 | `sizes`, `retained`, `original_lost`, `original_recovered` | The three readings are functions of the same 24 complete cases. The middle reading alone cannot reconstruct the first. |
| 240.4 | `prime_no_intermediate` | Integer refinements and the divisor property of the total multiplier are inputs. |
| 240.5 | `denominator_at_depth`, `repeated_ratio`, `repeatable_integral`, `finite_capacity` | Exact repetition from one positive integral starting size excludes a nonintegral reduced factor at arbitrary depth. |

## Addendum 239

[Area](lean/Area.lean) separates the exact comparisons from the continuous interpretation.

| Text | Principal Lean results | Scope |
|---|---|---|
| 239.1 | `peak_ratio`, `common_ratio`, `ratio_strict`, `ratio_reduced`, `no_integer_increase` | The factorial identities and the common set of receiving positions specify the finite count. The power ratio is reduced. The native product rule requires the full set of joint assignments. |
| 239.2 | `room`, `limit_transfer` | `Cut` supplies arbitrarily close rational comparison levels. `Bounds` states the four implications of the upper and lower logarithmic estimates. The equivalence of the limiting comparisons follows from them. The integral estimate is proved in the text. |
| 239.3 | `count_bonus`, `axial_growth`, `bracket_difference`, `adjacent_vanishes` | A strict binomial drop at the next mark adds at least four axial pairs. The shared normalized count limit from Addendum 208 and tight rational brackets are inputs. The passage to the ratio uses continuity of the exponential in the text. |
| §239.4 | `binomial_four`, `marks_four` and [the Python checker](checks/reproduce.py) | Lean checks the small counts. Independent integer cross multiplication reproduces the larger table and rounds its last column exactly. |
| 239.4 | `grid_endpoints`, `grid_increment`, `fine_grid`, `equal_subdivision` | Rational subdivisions and the abstract equal-step argument are checked. The abstract result assumes an available positive share. The real square-root construction and sufficient separation of the floored marks are given in the manuscript. |

## Reading the audit

[Audit.lean](lean/Audit.lean) checks all seven project modules, including compiler-generated proof declarations. It fails on an unapproved axiom dependency. The allowed foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`. The choice principle supports selecting a representative for an attained record.

The inventory lists 21 named theorems in Area, 47 in Renewal, 4 in Partitions, 22 in Readability, 12 in Gains, 7 in ExactMean and 17 in Passages. Those **130 named theorems** include auxiliary lemmas. The full audit contains 312 entries when generated theorem declarations are included. The [Python examples](verification/examples.txt) are reproducibility checks outside Lean.
