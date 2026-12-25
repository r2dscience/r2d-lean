# Addendum 208 · Proof index

[Manuscript](text/addendum-208-multiplicity-before-gravitational-area.md) · [Aggregate import](R2D208.lean) · [Verification log](verification/run.txt)

Each source file defines one namespace below R2D208. Thus the proof called `single_mark` in Native has the full name R2D208.Native.single_mark. A numbered argument often uses several lemmas. The counts in the build log refer to individual named declarations.

## From the ordered mark to area

| Manuscript | Lean modules and principal results |
|:---|:---|
| Opening and Theorem 208.1 | [Opening](R2D208/Opening.lean) checks `threshold_pair`, `first_band` and `surrounding_count`. [Binomial](R2D208/Binomial.lean) gives `signed_choose`, `log_increment`, `shell_iff`, `representative`, `support_count`, `disjoint_shells`, `shell_diff`, `band_card` and `band_diff`. |
| Theorem 208.2 | [Reference](R2D208/Reference.lean) proves `ordered_derivative`, `volume_derivative`, `shell_density`, `four_projections`, `signed_reference` and `unique_reference`. [Exchange](R2D208/Exchange.lean) supplies `linear` for positive additivity. |
| Theorem 208.3 | [Estimates](R2D208/Estimates.lean) proves `log2`, `step`, `sum_error` and `uniform`. [Approximation](R2D208/Approximation.lean) specializes the bounds in `increments`, `estimate`, `sandwich_sets` and `sandwich`. |
| Theorem 208.4 | [Sphere](R2D208/Sphere.lean) proves `eventual_size` and `shifted`. [Native](R2D208/Native.lean) proves `deficit`, `count_error`, `single_mark`, `cumulative`, `band` and `any_width`. |
| Theorem 208.5 | [Projected](R2D208/Projected.lean) gives `projected_iff`, `disk_sandwich`, `count_limit`, `log_product` and `product_limit`. [Calibration](R2D208/Calibration.lean) gives `rectangular` and `elementary`. Native combines the limits in `quarter`. |
| §208.7 | [Support](R2D208/Support.lean) gives `calibrated_area`. Calibration gives `ratio` and `log_change` at a common resolution. |

## From the area to the completion count

| Manuscript | Lean modules and principal results |
|:---|:---|
| Theorem 208.6 | [Cuts](R2D208/Cuts.lean) proves `sum_fibers`, `fraction_pos`, `fraction_le_one`, `cut_factor`, `one_calibration`, `fraction_one`, `all_substitutions` and `calibrated_univ`. The proportionality factor in Lean converts available count to completion count. The inverse converts back. |
| Theorem 208.7 | [Endpoints](R2D208/Endpoints.lean) gives `unique_cut`, `at_cut`, `inner`, `outer`, `increment` and `common_product`. Cuts gives `normalized`, `conserved`, `shell_step` and `same_shell_step`. |
| Theorem 208.8 | [Example](R2D208/Example.lean) proves `half_on`, `marginal`, `same_counts`, `active_fraction`, `free_fraction`, `signed_left`, `signed_right` and `counterexample`. The latter instantiates the abstract sign argument with six actual binomial layers. |
| Theorem 208.9 | Support gives `support_limit`. [Scaling](R2D208/Scaling.lean) gives `factor`, `doubling_iff`, `accumulated`, `calibration`, `oscillation_doubles`, `oscillation_values` and `oscillation_no_limit`. |
| Theorem 208.10 | Scaling gives `tail_bound`, `jump_iff`, `transfer`, `sharp_iff`, `drift_fails` and `drift_sharp`. The coefficient is signed. The zero case is a two-way implication. |

## Clock, ruler and support

| Manuscript | Lean modules and principal results |
|:---|:---|
| Theorem 208.11 | Support gives `angular_count` for finite additive commutative groups, including a cyclic register, and `patch` for the normalized restricted count. |
| Theorem 208.12 | Endpoints gives `record_count` and `tick_mix` for a dependent sum of partial records and endpoint ticks. |
| Theorem 208.13 | Exchange gives `symmetric`, `half_sum`, `exchange_iff`, `arithmetic_passes`, `quadratic_mixture`, `quadratic_excess` and `quadratic_fails`. |
| Theorem 208.14 and Corollary 208.14.1 | Support proves `factorization`, `calibration_iff`, `equal_steps` and `inverse_area`. The positive common factor cancels. The finite equivalence compares any two gaps. |
| Theorem 208.15 | Calibration proves `circular`, `identify`, `normalization`, `reciprocal_iff`, `alternative` and `doubling_static`. The last equivalence uses the normalized relation between the two metric coefficients and the completion fraction. |

## Scope of verification

- The finite shell is half open in the deficit. The cumulative count is strict. The projected count includes equality. Binomial symmetry lets the code use the absolute value of each signed index.
- The three-dimensional input Native.Discrepancy says that the closed integer ball count at squared radius t differs from (4π/3)t√t by o(t). The citation for this input is in §208.5. The planar input Projected.DiskLaw says that the count of the closed integer disk divided by t tends to π. The square-cover proof is in §208.6. These two estimates enter the relevant theorems as explicit arguments. The proof of the deficit limit and all finite counting results are independent of them.
- The assignment product in §208.6 assumes the receiving identity and coverage specified in the manuscript. Lean computes the size of the full assignment space and its peak-to-adjacent ratio. Addendum 202 supplies the interpretation of that space.
- Endpoints represents the admissible pointer condition by a monotone choice of the outer endpoint with fixed endpoint values. The short reduction of the neighbor rule to this condition is in §208.9. The six sites in Example are numbered from 0 through 5. Its comparison returns true for a positive sign. Three signs use odd parity of positives, two signs use equal signs.
- The limiting fraction is a separate hypothesis in the transfer to the continuum. The oscillation and drift examples are tests of real functions. The six-shell example is an explicit finite joint domain.
- The static relation uses the derivative identity of the circular clock and a constant calibrated support comparison. The physical assignment of the ruler, the clock and the proper intervals, the passage to a differentiable limit and the circular recurrence law belong to the manuscript. The proof tests the consequences of those inputs. It makes no fit to orbital data.

The complete [axiom report](verification/axioms.txt) lists the dependencies of every theorem. Explicit premises are visible in theorem statements. The audit cannot establish a physical identification.
