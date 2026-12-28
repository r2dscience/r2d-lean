# Proof map for Addendum 237

[Manuscript](text/addendum-237-the-radial-form-of-an-atomic-orbital.md) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

Edits uses nonnegative integer weights for the common rule and square rates for the cleared change of measure. Lifts separates the angular order on a division of marks. Channels uses p/q for the squared decay. The theorem `all_orders` is uniform in the polynomial order k and the count t. The theorem `state_nonzero` verifies the endpoint when p is nonzero and d is positive.

Shell starts with the factorial moment functional obtained in the text by integration by parts. Its monic coefficient hypotheses are explicit. Routes accepts derivative values and the independence of two tests as inputs. The analytic arguments for summability, the continuum limit, actual integrals, regularity and the physical length calibration appear in the manuscript. The supplementary perturbation argument is checked separately by symbolic calculation.

Each row gives the source line of the named theorem and the part of the argument it supports. The [complete index](verification/theorems.csv) records its dependencies.

## [Edits.lean](Edits.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §237.2 | Common increments for separate weights. | [`adjacent` (21)](Edits.lean#L21), [`first_growth` (27)](Edits.lean#L27), [`level_iff_affine` (38)](Edits.lean#L38) |
| §237.3 | The two rows of the contrast test and an example with only common totals. | [`extension_iff` (80)](Edits.lean#L80), [`removal_iff` (101)](Edits.lean#L101), [`positive_rules` (115)](Edits.lean#L115), [`level_alone_insufficient` (124)](Edits.lean#L124) |
| §237.3 | Level counts and directional excess. | [`weighted_totals` (138)](Edits.lean#L138), [`incidence_counts` (147)](Edits.lean#L147), [`reciprocal_count` (157)](Edits.lean#L157), [`square_incidence` (168)](Edits.lean#L168) |
| §237.4 | Balance on a link and change of measure for square rates. | [`stationary_edge` (190)](Edits.lean#L190), [`constant_zero` (201)](Edits.lean#L201), [`conjugate` (210)](Edits.lean#L210), [`conjugate_powers` (227)](Edits.lean#L227), [`positive_excess` (235)](Edits.lean#L235) |

## [Lifts.lean](Lifts.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §237.5 | Incidence commutator and initial cancellation. | [`commutator` (21)](Lifts.lean#L21), [`expand` (36)](Lifts.lean#L36), [`pascal_balance` (39)](Lifts.lean#L39), [`seed_invisible` (66)](Lifts.lean#L66), [`second_order` (72)](Lifts.lean#L72) |
| §237.5 | Extension and the first nonvanishing level. | [`pull_level` (83)](Lifts.lean#L83), [`step_factor` (100)](Lifts.lean#L100), [`insert_raised` (109)](Lifts.lean#L109), [`fact_positive` (129)](Lifts.lean#L129), [`self_ways` (140)](Lifts.lean#L140), [`skip_position` (143)](Lifts.lean#L143), [`only_one` (172)](Lifts.lean#L172), [`first_level` (185)](Lifts.lean#L185) |
| §237.5 | Removal, extension and separation in (237.13)–(237.14). | [`term_remove` (198)](Lifts.lean#L198), [`remove_H` (212)](Lifts.lean#L212), [`lower_level` (227)](Lifts.lean#L227), [`raised_formula` (240)](Lifts.lean#L240), [`insert_H` (254)](Lifts.lean#L254), [`below_H` (272)](Lifts.lean#L272), [`separate` (280)](Lifts.lean#L280) |

## [Channels.lean](Channels.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §237.7 | Forward and backward differences on the binomial basis. | [`pascal` (17)](Channels.lean#L17), [`distinguished` (22)](Channels.lean#L22), [`forward` (45)](Channels.lean#L45), [`backward` (53)](Channels.lean#L53), [`no_tail` (75)](Channels.lean#L75) |
| §§237.7–8 | Coefficient rule for discrete and limiting polynomials. | [`coefficient_rule` (84)](Channels.lean#L84), [`laguerre_rule` (104)](Channels.lean#L104) |
| §237.7 | Finite sums with a remainder and the equation at every order. | [`binomial_step` (114)](Channels.lean#L114), [`linear_step` (124)](Channels.lean#L124), [`partial_rule` (139)](Channels.lean#L139), [`all_orders` (171)](Channels.lean#L171) |
| §237.7 | Evaluation at zero and a nonzero solution. | [`constant_term` (175)](Channels.lean#L175), [`zero_row` (184)](Channels.lean#L184), [`state_nonzero` (190)](Channels.lean#L190) |

## [Shell.lean](Shell.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §237.9 | Factorial moments, vanishing lower terms and positivity. | [`fact_pos` (19)](Shell.lean#L19), [`short` (24)](Shell.lean#L24), [`diagonal` (32)](Shell.lean#L32), [`next` (37)](Shell.lean#L37), [`lower` (44)](Shell.lean#L44), [`norm_pos` (47)](Shell.lean#L47) |
| §237.9 | The first moment of a monic polynomial with the specified next coefficient. | [`successor` (51)](Shell.lean#L51), [`last` (64)](Shell.lean#L64), [`normal` (75)](Shell.lean#L75), [`first_moment` (87)](Shell.lean#L87), [`shell_moment` (109)](Shell.lean#L109) |
| §§237.1, 237.9 | Common reciprocal mean length and the second shell. | [`common_length` (121)](Shell.lean#L121), [`second_shell` (128)](Shell.lean#L128) |

## [Routes.lean](Routes.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §237.11 | Pointwise difference of the two operations in (237.31). | [`difference` (17)](Routes.lean#L17) |
| §237.11 | Coefficient constraints under all tests or two independent tests. | [`all_tests` (26)](Routes.lean#L26), [`two_tests` (34)](Routes.lean#L34), [`forced` (50)](Routes.lean#L50), [`sufficient` (61)](Routes.lean#L61) |
| §237.11 | One test leaves freedom. A second independent comparison removes it. | [`one_test_insufficient` (67)](Routes.lean#L67), [`second_pair` (73)](Routes.lean#L73) |
