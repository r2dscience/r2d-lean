# Proof guide · When Do Two Rulers Count as One?

[Manuscript](text/addendum-192-when-do-two-rulers-count-as-one.md) · [Index of Lean declarations](Index.md) · [Reproduction instructions](README.md)

The count determines **which comparisons change and their logarithmic measure**. The common comparison determines **the score of a change**. The logical separation can be read directly from `mean_response` in [Assembly.lean](R2D192/Assembly.lean). Its first argument is an arbitrary real-valued function of two signed readings. It proves

$$
\overline D_J=[J(q,g)-J(-q,g)]\,L(X,Y).
$$

The coefficient can be tested at a single recurrence. Whether either ruler can stand in for the other throughout all later comparisons is a stronger question.

## Reading the formalization

The namespace is `R2D192`. Given a finite domain `ι`, the map `X` gives its initial reading. The composition `f ∘ X` is the receiving reading. Each realization has the same statistical weight. The domain is nonempty wherever a physical mean or uniform doubling is used. A realization always belongs to its own class.

| Manuscript | Lean expression | Meaning |
| --- | --- | --- |
| $C_X(i)$ | `substitutes X i` | The entire class of $i$ |
| $w_i$ | `width X i` | Number of realizations in that class |
| $\sigma_w(j)$ | `mark w j` | Whether $j<w$, encoded by $+1$ or $-1$ |
| $\lambda_j$ | `stepWeight j` | $\ln(j+1)-\ln j$ for $j\ge1$ |
| $H(X)$ | `readingEntropy X` | $\ln N-N^{-1}\sum_i\ln w_i$ |
| $L(X,Y)$ | `logLoss X Y` | Mean logarithmic increase within classes |
| $\overline D_J$ | `meanResponse J q g X Y` | Mean score change with the receiving answer held fixed |
| $J_\rho$ | `joint r` | The score of (192.14), with $r=\rho$ |
| (192.16) | `SameAfter J P` | Equal scores under every common pair of additive offsets |
| (192.11), (192.17), (192.18) and simultaneous reversal | `Calibrated J P r` | Hypotheses of Theorem 192.6 with $\gamma=4r$ |

## Concordance

The [index](Index.md) gives the exact source line for each declaration. The entries below identify the main proof steps.

| Statement | Source | Checked claims |
| --- | --- | --- |
| Opening lemma, (192.1) | [Thresholds](R2D192/Thresholds.lean), [Permissions](R2D192/Permissions.lean) | `retained_inputs`, `added_iff`, `added_count` and `added_chain` give inclusion, cardinality, union and disjointness. |
| Theorem 192.1 | [Permissions](R2D192/Permissions.lean) | `Three.total_log` identifies the total with $3L$. `Three.cost_decomposition` and `Three.strict_gap` prove `Three.no_fixed_weights`. The four necessary groupings already use only Boolean outputs. Directed weights can differ. |
| Theorem 192.2 | [Thresholds](R2D192/Thresholds.lean) | `changed_iff`, `changed_orientation`, `no_second_flip` and `chain_support` give the exact set of changed questions. `positive_weight` and `width_ratio` give the logarithmic measure. |
| Theorem 192.3 | [Assembly](R2D192/Assembly.lean), [Permissions](R2D192/Permissions.lean) | `all_tests_response` starts with all $N-1$ questions. `mean_response`, `log_loss_entropy` and `mean_chain` give the factorization, entropy difference and composition. |
| Theorem 192.4 | [Scalar](R2D192/Scalar.lean), [Main](R2D192/Main.lean) | `fixed_squares`, `scalar_rigidity` and `common_square` use three reciprocal settings of fixed marks. `two_settings` gives the exact exception. `log_balance` and `single_reversal_iff` check what changes when the rulers themselves vary. |
| Theorem 192.5 | [Main](R2D192/Main.lean), [Comparison](R2D192/Comparison.lean) | `coefficient_identity`, `crossover_bound`, `null_iff_four` and `one_offset` prove (192.13) and the subtraction test. `calibrated_contrast` carries the difference to a selected pair. |
| Section 192.7 | [Comparison](R2D192/Comparison.lean), [Main](R2D192/Main.lean), [Assembly](R2D192/Assembly.lean) | `weighted_squares`, `joint_nonnegative`, `joint_average`, `joint_contrast`, `joint_residual` and `four_records` check the family and the four positions. `half_doubling` and `square_doubling` give two and four on the same count. |
| Theorem 192.6 | [Classification](R2D192/Classification.lean) | `calibrated_pair`, `scaled_pair`, `classify_joint` and `calibration_iff_joint` establish both directions on all real inputs. `coefficient_bounds` gives $0\le\rho\le1$ under the two sign conditions. |
| Corollary 192.1 | [Comparison](R2D192/Comparison.lean), [Classification](R2D192/Classification.lean), [Main](R2D192/Main.lean) | `one_under_continuations` relates the test to Addendum 190. `subtract_one`, `one_offset`, `cancellation_iff_same`, `same_iff_square` and `homogeneous_four` prove the equivalences. |
| Section 192.9, (192.20) | [Offset](R2D192/Offset.lean) | `varying_average`, `varying_contrast` and `varying_cancels` verify the calibrated tests. `varying_separates` gives 9 and 7. `varying_not_same` and `varying_not_homogeneous` establish the failures. |
| Corollary 192.2 | [Assembly](R2D192/Assembly.lean), [Main](R2D192/Main.lean) | `log_loss_doubling` and `area_from_contrast` prove (192.21) using the two stated comparisons. `four_iff_same` and `conditional_area` give the result under the full classification hypotheses. |

## Which assumptions determine four?

**At crossover.** Let $A=J(P,P)$ and $B=J(-P,P)$. Balance fixes $A+B=4P^2$. Thus $A-B=4P^2$ exactly when $B=0$. Equality of the separate ruler lengths alone leaves $B$ free. The two scores in Section 192.7 give different values of $B$ while preserving those lengths.

**At a selected recurrence.** In `area_from_contrast`, the arguments `balanced` and `stable` fix the crossover sum and carry the crossover difference to the chosen pair. The hypothesis `d` fixes the doubling at each realization. The argument `readout` identifies the physical area increment with the mean score change. The algebra holds for any real scales satisfying the stated equalities. The manuscript uses the physical restriction $qg=P^2=\ell_P^2$.

**At every common addition.** The hypotheses in `Calibrated` extend the two orientation scores off the curve $qg=P^2$ by positive common scaling, reversal and the separate axes. No polynomial form is assumed. The example in [Offset.lean](R2D192/Offset.lean) retains the coefficient four at every calibrated pair and separates the two presentations under a later addition.

**Physical scope.** The proofs take the two scales from Addendum 52 as inputs. A horizon law must specify which comparisons are permitted and why the mean score change measures area with unit weight. No absolute entropy reference, area normalization or physical availability of the subtraction is inferred from the finite count.
