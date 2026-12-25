# Addendum 206 · Proof index

Each listed declaration is in the namespace `R2D206` followed by its module name. For example, the combined conclusion of Theorem 206.7 is `R2D206.Identification.pi_before_geometry`. The [audit](verification/axioms.txt) lists the full name and axiom dependencies of every theorem.

## From the binary assignments to π

| Manuscript | Checked result | Source and declarations |
|---|---|---|
| §§206.1–2, (206.1–2) | A marked subset represents an assignment. Reading its cardinality gives the binomial fiber. Separate pairing and repeated pairing have different joint counts. | [Assignments](R2D206/Assignments.lean) · `fiber_eq`, `fiber_count`, `all_count`, `joint_counts`, `four_places`, `count_ratio` |
| (206.3) | The central multiplicity is maximal. The normalized sum squared equals the paired count. | [Multiplicity](R2D206/Multiplicity.lean) · `largest`, `assignments`, `mass_formula`, `mass_sq`, `paired_count` |
| Theorem 206.1, (206.4) | The upper recurrence, lower increment, strict nesting and vanishing widths give a unique common number and both endpoint limits. | [Multiplicity](R2D206/Multiplicity.lean) · `ratio_step` and [Bounds](R2D206/Bounds.lean) · `binary_rule`, `lower_step`, `steps`, `width`, `count_limit`, `shrinking`, `common_number` |
| Theorem 206.1, (206.5) | The Wallis identification yields limits π and √π and validates every interval. | [Multiplicity](R2D206/Multiplicity.lean) · `wallis_identity`, `coefficient_limit`, `mass_limit` and [Bounds](R2D206/Bounds.lean) · `pi_bounds` |

The finite recurrence uses a factorial identity for the finite Wallis product. The general convergence and uniqueness argument assumes only the recurrence and its starting value. The identification invokes [mathlib’s Wallis theorem](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Real/Pi/Wallis.lean).

## From mixed reversal to a count

| Manuscript | Checked result | Source and declarations |
|---|---|---|
| Proposition 206.2, (206.6–7) | The clipped integer count is realized by labels, respects the specified symmetries and scaling, and gives 50 versus 60. | [Counter](R2D206/Counter.lean) · `card_positive`, `reciprocal`, `even_left`, `even_right`, `complementary`, `square_scaling`, `mixed_failure`, `not_parallelogram` |
| Theorem 206.3, (206.8–10) | Nine meetings give 480 versus 460. Independent cyclic placements remove arbitrary fixed meeting weights up to a common factor. The two signed identities force the doubled law. | [Counter](R2D206/Counter.lean) · `nine_totals`, `mixed_difference` and [Reversal](R2D206/Reversal.lean) · `independent_cycles`, `balanced`, `nine_meetings`, `scaled_difference`, `opposite_sum`, `doubled_law` |
| Theorem 206.4, (206.11–12) | Halving and the unique decomposition into a parallelogram score and a remainder constant modulo doubles hold on additive commutative groups under the stated hypotheses. | [Reversal](R2D206/Reversal.lean) · `halving_law`, `remainder_mod_doubles`, `decomposition_iff`, `unique_core` |
| Corollary 206.4.1, (206.13) | Two families of unit-direction tests suffice on the integer lattice. Three calibrations remove the parity term. The counterexample passes reversal and fails doubling. | [Reversal](R2D206/Reversal.lean) · `quadratic_lattice`, `lattice_normal_form`, `three_calibrations`, `unit_tests_iff` and [Examples](R2D206/Examples.lean) · `parity_nonnegative`, `parity_passes`, `parity_failure` |
| Theorem 206.5, (206.14–15) | Nonnegativity at all integer settings is equivalent to the disk inequality for a positive total. Each rational point has a realization. | [Counts](R2D206/Counts.lean) · `positive_iff`, `contrast_iff`, `rational_realization`, `rational_readings` and [Identification](R2D206/Identification.lean) · `tested_contrasts` |

The two unit-direction tests range over **every** first mark. Only the three doubling calibrations are individual evaluations.

## From a reversible exchange to the domain

| Manuscript | Checked result | Source and declarations |
|---|---|---|
| Theorem 206.6, (206.16–18) | Pool preservation and the zero reading give a real-linear extension on the available pairs. Extremal bounds and the fixed mixture determine the nonidentity action on the domain. | [Exchange](R2D206/Exchange.lean) · `extend_pooled`, `extremal_pair`, `entry_bounds`, `sharp_bounds`, `matrix_choices`, `unique_exchange`, `pooled_exchange` |
| Theorem 206.7, (206.19–20) | Exact denominator growth proves infinite order. The generated rotations are dense. Closedness, pooling and the coordinate bound select the closed disk and give its area. | [Disk](R2D206/Disk.lean) · `numerator_residues`, `denominator_dvd`, `no_return`, `distinct_steps`, `dense_turns`, `selected_disk`, `selected_area` |
| Theorem 206.7, combined | The hypotheses have a concrete realization. The combined theorem concludes the exchange formula on the domain, disk equality, its area, convergence of the binary coefficient to that area and enclosure by every positive-depth interval. | [Examples](R2D206/Examples.lean) · `realization` and [Identification](R2D206/Identification.lean) · `pi_before_geometry` |
| Theorem 206.8, (206.21–22) | The linear exchange fixing a specified nonzero direction has the stated matrix. A disjoint sum of matching pairs gives the total count. Substitution yields the score and the parallelogram identity. | [Exchange](R2D206/Exchange.lean) · `reference_matrix` and [Counts](R2D206/Counts.lean) · `matching_count`, `recover_count`, `out_parallelogram` |

Lean represents two contrasts as the real and imaginary components of one complex number. The hypotheses use an axis bound, signed exchanges and preservation of all real convex mixtures in the limiting domain. The disk equation and norm preservation are conclusions of this calculation. The evaluation of its measure uses [mathlib’s formula for a complex closed ball](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean).

## Finite checks and interpretation

[checks.py](checks.py) orders rational directions by determinants and reproduces (206.23) through 4,100 directions. [count_checks.py](count_checks.py) checks the interval recurrence to 10,000 and compares selected values with exact binomial counts. The [record](verification/run.txt) prints the bounds rounded outward. The construction and convergence of the polygon areas, the interpretation of the generated reference family, and the physical reading of repeated occupancy are written arguments. They are outside the theorem count.
