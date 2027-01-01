# Proof guide · Addenda 264–266

The identifiers below omit the common `R2D.` prefix. Every public declaration has a file and line number in the [theorem index](verification/index.tsv). The [statement log](verification/statements.log) includes hypotheses. Read the source for the meaning of the structures and predicates. The [build](verification/build.log), [axiom audit](verification/axioms.log), [toolchain version](verification/toolchain.log) and [example results](verification/examples.log) are included.

## 264 · Interaction in a compatible count

| Result | Lean source and entry points | Scope |
| --- | --- | --- |
| Proposition 264.1 | [A264](R2D/A264.lean) · `A264.sufficient_iff`, `A264.profile_after_steps` | Finite representative catalogue with decidable reading equality. Iteration uses a test family closed under the admitted prefixes. |
| Theorem 264.2 | [Support](R2D/Support.lean) · `Support.minimal_iff`, `Support.reciprocal` and [A265](R2D/A265.lean) · `A265.Count.cross_symm` | Positive rational comparisons over all binary backgrounds. The set of essential coordinates is contained in every determining set and itself determines the answer. |
| Equation 264.3 | [A264](R2D/A264.lean) · `A264.comparison_at_anchor` | A single positive anchor permits cancellation. |
| Theorem 264.3 | [A264](R2D/A264.lean) · `A264.W_power`, `A264.cross_power`, `A264.PowerRule.rescale`, `A264.interaction_iff`, `A264.some_background_iff` | A list of occurrences allows repetitions. The common direction test and independent composition supply the count. The cross identity is proved with products and natural exponents. |
| Examples | [A264](R2D/A264.lean) · `A264.admits_iff_peer_test`, `A264.shared_example`, `A264.separate_example`, `A264.three_site_example` and [Support](R2D/Support.lean) · `Support.hidden_reading` | The four-switch test, the two pairs of permissions, the three-site sharing table and the effect of summing a reading. |
| Proposition 264.4 | [Inversion](R2D/Inversion.lean) · `Inversion.recover`, `Inversion.realizable_iff` | For a fixed pair, subset summation and inclusion–exclusion are inverse on integer exponent tables. Nonnegative inverted entries characterize the natural group counts for that pair. |

The logarithm of the interaction ratio is a mathematical reading of the exact multiplicative identity. The admissible moves in §264.5 are specified independently. Sharing alone gives no general adjacency rule for them.

## 265 · The Ising form

| Result | Lean source and entry points | Scope |
| --- | --- | --- |
| Theorem 265.1 | [A265](R2D/A265.lean) · `A265.Count.edge_constant`, `A265.Count.factorized_iff`, `A265.Count.uniform_iff` | Both directions on a simple, undirected, triangle-free geometry. Counts are positive natural numbers invariant under permutation. Ratios use exact cross multiplication. Uniformity is an additional test. |
| Equation 265.3 | [Exchange](R2D/Exchange.lean) · `Exchange.agree_iff`, `Exchange.fixed_total_integer` | Given connectivity at each total, move ratios determine the count up to a factor per total. A common denominator suffices for bounded totals. The argument from graph connectivity to paths of exchanges is in the text. |
| Proposition 265.2 | [A264](R2D/A264.lean) · `A264.same_total_cancel`, `A264.geometric_residual`, `A264.symmetric_residual` | Integer recurrence after clearing denominators and its symmetric case. The converse follows by substitution in the manuscript. |
| Equations 265.4–265.5 | [A265](R2D/A265.lean) · `A265.six_incidence`, `A265.half_boundary`, `A265.cubic_weight`, `A265.spin_coefficients` and [Energy](R2D/Energy.lean) · `A265.LogScale.ising` | Degree six and equal factors enter as data. The additive identity uses the all-unmarked reading as reference, clears a factor of four and assumes the displayed laws of a logarithmic scale. |

The assignment of physical units in (265.6), the label construction in (265.7) and the argument applying the graph assumptions to the periodic lattice are written in the manuscript. The two shape counts and the six-arrangement example are checked by enumeration in [pressure.py](checks/pressure.py).

## 266 · Arithmetic and pressure

| Result | Lean source and entry points | Scope |
| --- | --- | --- |
| Proposition 266.1 | [Filter](R2D/Filter.lean) · `Filter.exact_modulus_iff`, `Filter.least_seven`, `Filter.euler_filter`, `Filter.seven_phase_gluing` | Minimal cyclic mismatch modulus, six-end integer filter and unnormalized phase sum under explicit primitive-root laws. |
| Theorem 266.2 | [Filter](R2D/Filter.lean) · `Filter.unique_survivor`, `Filter.partition_collapse`, `Filter.bond_partition` | Finite enumeration with no duplicate split records, covering the sites and including each joined row. The integer-weight sum collapses to the compatible partition. The rational function field and trace in (266.6) are handled in writing. |
| Theorem 266.3 | [Division](R2D/Division.lean) · `Division.expansion`, `Division.pressure_division` | Given an integer numerator of degree at most 3n and n vanishing expansion coefficients at one, construct an integer quotient of degree at most 2n. The bit expansion proving the vanishing, formal logarithmic derivative, volume cancellation and stabilization are written arguments. |
| Equations 266.9–266.10 | [Arithmetic](R2D/Arithmetic.lean) · `Arithmetic.certified`, `Arithmetic.length_clear` and [Rows](R2D/Rows.lean) · `Rows.row1` through `Rows.row12` and `Rows.size1` through `Rows.size12` | Evaluation at integer arguments, exact coefficient list identities and length checks. The density data are external inputs to Lean. The recursive program and the formal residue change of variable are outside the kernel proof. |
| Equation 266.13 | [Moment](R2D/Moment.lean) · `Moment.pointwise`, `Moment.exists_scale`, `Moment.moment_bound` | Integer and finite rational versions of the moment estimate, conditional on the resolvent bound. The location of the complex zeros and the resolvent identity are proved on paper. |
| Equations 266.14–266.16 | [Tail](R2D/Tail.lean) · `Tail.one_step`, `Tail.finite_tail` and [Limit](R2D/Limit.lean) · `Limit.bounded_limit`, `Limit.pressure_limit` | Finite telescoping under ordered scalar, inverse root and moment hypotheses. The limit transfer proves convergence of both sequences to one value with the same signed error from the stable finite bounds, order completeness and error decay. |

The last two modules formalize separate implications. Instantiating them with the real spectra and actual finite-volume pressure requires the analytic arguments in §§266.6–7. There is no end-to-end Lean theorem in this package from the cubic lattice definition to the infinite-volume pressure.

## External references for comparison

These links identify upstream files at the same repository revision as the comparison data. They are not imported into the local build. No independent audit of the upstream project is claimed.

- [Li et al., manuscript version 1](https://arxiv.org/abs/2612.31314v1)
- [Upstream divisibility and degree](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII/Results/Arithmetic/DivisibilityAndDegree.lean#L107)
- [Upstream spin normalization](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII/Results/Arithmetic/SpinNormalization.lean#L21)
- [Upstream coefficient reconstruction](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII/Results/Arithmetic/CoefficientReconstruction.lean#L18)
- [Upstream field series and remainder](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII/Results/Pressure/FieldSeriesAndRemainder.lean#L239)

The source manuscripts link the R²D axioms and earlier addenda at the point of use.
