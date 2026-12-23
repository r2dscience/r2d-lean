# Addendum 190 · Proof guide

**Josh E. Baker · R²D Formal Foundations · December 23, 2026**

[Canon chapter](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) · [All declarations](Index.md) · [Build and checks](Verification.txt)

## The counted objects

A table is a function from two positions to a natural number. A cell counts complete admissible comparison records. Equal row and column totals are hypotheses, and the table is fixed when the marks reverse. The code calculates the signed sums in every cell before it collects like terms. The score is real, even and zero at zero. Positivity at one is introduced only where cancellation or division needs it.

The comparison retains the mean. An equality of means need not preserve the full distribution, and it does not assert that a physical process hides orientation. Neither the switch enumeration nor the elevation of the magnitudes to reference settings supplies such a law.

## Numbered theorems

| Article | Lean declarations | What was established |
| --- | --- | --- |
| Opening lemma, Section 190.1 | [Response.through_iff, change_iff, one_iff, change_gap, through_placements](R2D190/Response.lean) | A response is defined on the retained class exactly when it is constant on every class for every common test. For changes, any fixed difference in initial readings can persist. Applied to the two orientations, the response factors through One for all three placements exactly under (190.6). |
| 190.1, equation (190.2) | [Extension.nine_pairs](R2D190/Extension.lean) | Every cell has one record. The difference of the means times nine is the score at two less four times the score at one. |
| 190.2, equations (190.3)–(190.4) | [Pairs.block_count, total_blocks, gap_formula](R2D190/Pairs.lean) and [Placement.mean_gap, must_meet, fixed_ratio, four_iff_third](R2D190/Placement.lean) | For arbitrary dimension the four sums come from the actual joint count. In dimension three the exceptional intersection is positive under equal means and a positive unit score. The ratio equals four exactly when the intersection counts a third of its row. |
| 190.3, equations (190.5)–(190.6) | [Placement.pooled_gap, pooled_iff, separate_iff, divisibility, all_placements](R2D190/Placement.lean) | Pooling selects the ratio for every balanced table. Requiring equality separately selects the corresponding uniform row. Testing all exceptional rows and columns selects the uniform table. |
| 190.4, equation (190.10) | [Extension.n_pairs, invariant_iff_natLaw, invariant_iff_square](R2D190/Extension.lean) and [Scaling.rat_scale, real_scale, quadratic_iff](R2D190/Scaling.lean) | For one large and n small entries the characteristic equation is derived from the full Cartesian sum. Integer scale comparisons imply rational homogeneity by clearing denominators and reflecting. Density and continuity give real homogeneity. The converse is included. |
| 190.5, equation (190.11) | [Calibration.score_pow, power_bound, score_cross_le, score_log, score_iff](R2D190/Calibration.lean) | Order and additivity on independent products of positive integer counts give precisely nonnegative multiples of the natural logarithm. The Lean argument bounds the cross product by comparing powers, then uses an arbitrarily large integer to eliminate the bounded error. No value at zero is needed. |

Every name above is relative to the R2D190 namespace. The [index](Index.md) provides line links to each declaration.

## Finite comparisons and limitations

- [Switches](R2D190/Switches.lean) enumerates all six marks and all 216 ordered triples without duplication. It proves that 90 are permitted and each direction has 15 realizations. Complementing the switches reverses the contrasts. Triples of direction 12 have four ordinary and one oppositely oriented double-scale realization at each exceptional position. Direction 34 reverses this count. The module doubles the marks to work with exact integers and verifies the normalization on all 30 triples.
- [Examples](R2D190/Examples.lean) checks both 90-record joint tables from equation (190.7). These are comparison records, distinct from the 90 admissible switch triples. The tables and scores vary together. The sixfold score uses piecewise linear interpolation in absolute value. The initial, aligned, shifted and pooled means are proved for exact real scores. Exchanging the two scores between the tables breaks aligned equality.
- [Pairs.pooled_signs](R2D190/Pairs.lean) proves that pooling opposite reference signs automatically hides reversal for any even score. [Centered.centered_fourth](R2D190/Centered.lean) proves the more general fourth-power counterexample for arbitrary finite zero-sum lists paired independently. [Tests](Tests.lean) also gives pooled equality with a nonuniform row and failure of separate equality when a row total is four.
- [Bridge](R2D190/Bridge.lean) proves the exact integer grid, doubling of the mark under four independent copies and a construction satisfying both laws at every nonnegative scale. The physical algebra starts with product_of_responses. The variables p and w there stand for π and ℏ. The conditional_area theorem takes the sign and coefficient of the area response, the thermal energy and the reversible balance as premises. An additional lemma shows that a finite area increment law determines the absolute entropy only up to an additive constant. No statement here derives Einstein gravity, the thermal response, the entropy baseline or an identification of switches with horizon microstates.
- [Python checks](checks.py) independently compute the finite examples, including the normalized triple comparison, all 2,540 balanced tables with margins from one through eight and all 22,860 exceptional placements. The integer identities for the marks, the power bounds and the fourth-power example are additional finite checks. These computations supplement the unbounded proofs.

## Scope of the audit

The designated library contains 102 explicitly named theorems in ten source modules. The eleventh module imports the other ten. The Lean audit inspects all 175 theorem declarations including generated helpers. It rejects new logical axioms and any transitive dependency outside propositional extensionality, quotient soundness and classical choice. The external physics statements in the article remain hypotheses of the algebraic result. The scripts do not use native proof evaluation, proof placeholders or unchecked oracle results.
