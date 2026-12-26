# Which distinctions survive the comparison?

[Addendum 212](text/addendum-212-mercury-between-perihelia.md) · [Lean entry point](R2D212.lean) · [Tests](Tests.lean) · [Audit](verification/axioms.txt) · [Build record](verification/run.txt)

The 130 named declarations include intermediate lemmas. The numbered results in the manuscript comprise one proposition, seven theorems and two corollaries.

## From counting to the clock

| Manuscript | Lean entry points | Statement checked |
|---|---|---|
| §212.2 | [Counts](R2D212/Counts.lean) · `completion_fraction`, `fraction_in_range`, `same_visible` | From the given cardinalities, derive the normalized fraction and exhibit two fractions with equal visible count. |
| Proposition 212.1 | [Shell](R2D212/Shell.lean) · `local_ratio`, `integrated_drift`, `swept`, `four_marks` | Integrate the change in angular rate, evaluate both turns and both crossings and prove the gain is positive. |
| Theorem 212.2 | [Counts](R2D212/Counts.lean) · `admissible`, `occurrences_unchanged`, `marks_change`, `strict_iff`, `unchanged_iff` | Opposite signed transfers preserve the occurrence count. Ordered weights give an exact criterion for strict loss of clock marks. |
| Theorem 212.3 | [Turns](R2D212/Turns.lean) · `turning_constants`, `clock_scale`, `time_per_angle`, `time_per_mark` | From the two turning equations and conserved rates recover the common scale and the time per radial mark. The normalized angular momentum is J/p. |
| Theorem 212.4 | [Clock](R2D212/Clock.lean) · `period_pair`, `two_shifts` · [Signs](R2D212/Signs.lean) · `outward_pos`, `period_neg` | Reflection and integration give the two affine changes. The clock law gives strict signs throughout the specified band. |
| Theorem 212.5 | [Clock](R2D212/Clock.lean) · `passage_interval`, `two_crossings` · [Mercury](R2D212/Mercury.lean) · `contrast_coefficient`, `recover_from_times` | Eliminate the epoch and divide by a strictly negative coefficient. The turning radii and reference clock remain fixed. |
| Theorem 212.6 | [FixedTime](R2D212/FixedTime.lean) · `fixed_phase`, `fixed_time_integrated` · [Signs](R2D212/Signs.lean) · `clock_bound` · [Mercury](R2D212/Mercury.lean) · `same_time` | Differentiate a continuous local branch satisfying the equal-time equation. Both first variations follow. The angular variation stays positive and is strictly smaller than the fixed-mark gain. |
| §212.7 | [Nominal](R2D212/Nominal.lean) · `in_band`, `shell_metres`, `opposite_times`, `smaller_tangent` | At the nominal inputs the fixed-shell arc lies strictly between 295.08711 m and 295.08713 m. The actual decimal timing shifts are checked separately by quadrature and closed forms. |

The proofs use a positive scale K in the time weight. In the spherical model it is the product in (212.7). The admissible band gives a positive denominator, and `physical_scale` gives a positive K. The first-variation result assumes a continuous local solution through the outward mark. Its derivative follows from the equation.

## From fitting to the receiving count

| Manuscript | Lean entry points | Statement checked |
|---|---|---|
| Theorem 212.7 | [Fit](R2D212/Fit.lean) · `gram_injective`, `least_squares_unique`, `refit_affine`, `distinguish_iff`, `absorbed` | Full column rank gives the normal-equation solution. A distinct predicted vector survives exactly when the residual response is nonzero. |
| Corollary 212.7.1 | [Fit](R2D212/Fit.lean) · `rms_formula`, `refit_resolution` | In the RMS norm, the two closed balls separate strictly above twice the assigned error radius. Equality still allows contact. |
| Theorem 212.8 | [Passages](R2D212/Passages.lean) · `rows`, `Scores.rms_difference`, `pooled_center`, `each_count`, `pooled_count`, `each_le_pooled` | Derive the square identity from finite residuals. Preserve repeated labels, handle inactive groups, and count the intersection and pooled interval with their own weights. |
| Corollary 212.8.1 | [Passages](R2D212/Passages.lean) · `bracket_singleton`, `bracket_count` | Two active centers bracketing the reference leave only that parameter. Its count equals its label multiplicity. |
| §§212.11–12 | [Pooling](R2D212/Pooling.lean) · `benchmark_each`, `benchmark_pool`, `example_counts` | A two-row witness and a general criterion distinguish retaining each passage from pooling. |
| Printed score bounds | [Rounding](R2D212/Rounding.lean) · `rounded_table_counts`, `pooled_center_bounds` | Given the half-centimetre rounding bounds on the indicated entries, derive the counts and bound the pooled score minimizer by 0.0254 and 0.0262. |

## What the audit covers

[Audit.lean](Audit.lean) checks all named theorems against the standard logical dependencies. The physical calibration in (212.2), free geodesic interpretation, leading-order response model of §212.8, actual observations and choice of adjustable parameters are inputs. The range residuals and sensitivity trials are [numerical calculations](numerics/README.md). The rounding enclosure for the pooled score minimizer gives no statistical confidence interval for a physical calibration.
