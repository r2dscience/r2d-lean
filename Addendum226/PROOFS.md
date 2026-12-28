# Addendum 226 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

The enclosing multiplicity determines which changes can serve as references for one another. In the complete integer comparison, two shell readings of distinct directions give a positive squared interval when counted jointly and a negative squared interval when compared by difference.

## Scope of verification

The project contains 167 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Complete report, additive invariant and crossed agreements | [FourCell](FourCell.lean), [Recount](Recount.lean) |
| Largest compatible family, order test and transformed readings | [Comparison](Comparison.lean), [Order](Order.lean), [Frame](Frame.lean) |
| Opposed products with denominators cleared | [Directional](Directional.lean) |
| Shell identities, integer construction and determinant obstruction | [Shell](Shell.lean), [Difference](Difference.lean) |
| Equality of joint realizations and common reference tests | [Enclosure](Enclosure.lean) |

The real normalization of reference factors, the assignment of physical rulers and clocks and the identification of the two contrast systems are treated separately in the text.

## Source declarations

### FourCell

[`recover`](FourCell.lean#L27) · [`axial_factors`](FourCell.lean#L35) · [`additive_coordinates`](FourCell.lean#L42) · [`fixed_total`](FourCell.lean#L50) · [`equal_contrasts`](FourCell.lean#L57) · [`common_change`](FourCell.lean#L63)

[`fixed_total_changes`](FourCell.lean#L71) · [`linear_additive`](FourCell.lean#L93) · [`all_equal`](FourCell.lean#L98) · [`invariant_iff`](FourCell.lean#L101) · [`additive_int`](FourCell.lean#L114) · [`additive_linear`](FourCell.lean#L135)

[`invariant_additive_iff`](FourCell.lean#L153) · [`square`](FourCell.lean#L170) · [`square_sum`](FourCell.lean#L173) · [`unlike_pairs`](FourCell.lean#L179) · [`signed_pairs`](FourCell.lean#L186) · [`pair_sign`](FourCell.lean#L191)

[`pair_zero`](FourCell.lean#L195) · [`axis_products`](FourCell.lean#L199) · [`seven_one`](FourCell.lean#L216)

### Recount

[`four_terms`](Recount.lean#L43) · [`recount`](Recount.lean#L48) · [`comparison`](Recount.lean#L54) · [`dot_nonnegative`](Recount.lean#L61) · [`both_nonnegative`](Recount.lean#L68) · [`parts`](Recount.lean#L82)

[`representation`](Recount.lean#L89) · [`represent_pair`](Recount.lean#L93) · [`square`](Recount.lean#L103) · [`square_nonnegative`](Recount.lean#L106) · [`agreement_squares`](Recount.lean#L114) · [`off_diagonal`](Recount.lean#L118)

[`lower`](Recount.lean#L125) · [`pair_differences`](Recount.lean#L136) · [`upper`](Recount.lean#L144) · [`positive_denominator`](Recount.lean#L157) · [`beta_bounds`](Recount.lean#L165) · [`normalized_difference`](Recount.lean#L172)

[`half_threshold`](Recount.lean#L177) · [`separate_counts`](Recount.lean#L194) · [`balanced_test`](Recount.lean#L198) · [`signed_test`](Recount.lean#L200) · [`c_endpoints`](Recount.lean#L202) · [`direct_recount`](Recount.lean#L208)

[`thresholds_example`](Recount.lean#L212)

### Comparison

[`decode_scaled`](Comparison.lean#L41) · [`cross_agreement`](Comparison.lean#L49) · [`count_form`](Comparison.lean#L55) · [`flip_twice`](Comparison.lean#L61) · [`form_flip`](Comparison.lean#L63) · [`anchor_pair`](Comparison.lean#L66)

[`opposed_pair`](Comparison.lean#L69) · [`pair_symm`](Comparison.lean#L73) · [`square_product`](Comparison.lean#L76) · [`cauchy`](Comparison.lean#L80) · [`nonneg_of_square`](Comparison.lean#L86) · [`future_pair`](Comparison.lean#L96)

[`necessary`](Comparison.lean#L112) · [`sufficient`](Comparison.lean#L120) · [`greatest`](Comparison.lean#L130) · [`unique`](Comparison.lean#L133) · [`test_at_one`](Comparison.lean#L143) · [`directions`](Comparison.lean#L150)

[`pure_exchange`](Comparison.lean#L156) · [`first_test`](Comparison.lean#L163)

### Order

[`pair_back`](Order.lean#L19) · [`form_back`](Order.lean#L23) · [`strict_forward`](Order.lean#L26) · [`strict_pair`](Order.lean#L29) · [`norm_trial`](Order.lean#L51) · [`trial_form`](Order.lean#L56)

[`pair_trial`](Order.lean#L63) · [`proj_pos`](Order.lean#L69) · [`strict_trial`](Order.lean#L75) · [`tie`](Order.lean#L82) · [`perturb`](Order.lean#L91) · [`slack`](Order.lean#L98)

[`negative_test`](Order.lean#L110) · [`sign_change`](Order.lean#L120) · [`all_tests`](Order.lean#L138) · [`equal_if_all_tie`](Order.lean#L151)

### Frame

[`undo`](Frame.lean#L12) · [`preservation`](Frame.lean#L17) · [`references`](Frame.lean#L41) · [`moving_read`](Frame.lean#L45) · [`keeps_future`](Frame.lean#L49) · [`example_values`](Frame.lean#L54)

[`integral_comparator`](Frame.lean#L59) · [`cannot_read_fixed_total`](Frame.lean#L63) · [`one_axis_is_not_all`](Frame.lean#L67)

### Directional

[`square_nonneg`](Directional.lean#L37) · [`square_zero`](Directional.lean#L43) · [`norm_nonneg`](Directional.lean#L46) · [`norm_zero`](Directional.lean#L49) · [`denominator_pos`](Directional.lean#L59) · [`lagrange`](Directional.lean#L65)

[`gap`](Directional.lean#L73) · [`lower`](Directional.lean#L80) · [`equality_iff`](Directional.lean#L86) · [`along`](Directional.lean#L91) · [`at_origin`](Directional.lean#L95) · [`attained`](Directional.lean#L100)

[`least`](Directional.lean#L109) · [`all_nonnegative`](Directional.lean#L120) · [`all_positive`](Directional.lean#L127) · [`axes_fail`](Directional.lean#L146)

### Shell

[`square_order`](Shell.lean#L35) · [`mixed_nonnegative`](Shell.lean#L44) · [`q_join`](Shell.lean#L60) · [`q_diff`](Shell.lean#L65) · [`q_scale`](Shell.lean#L70) · [`boundary_sum`](Shell.lean#L74)

[`boundary_difference`](Shell.lean#L79) · [`boundary_forward`](Shell.lean#L84) · [`hopf_boundary`](Shell.lean#L92) · [`hopf_determinant`](Shell.lean#L102) · [`hopf_difference`](Shell.lean#L112) · [`zero_determinant`](Shell.lean#L118)

[`opposed_factorization`](Shell.lean#L127) · [`axial_split`](Shell.lean#L134) · [`north_boundary`](Shell.lean#L145) · [`north_hopf`](Shell.lean#L148) · [`split_identity`](Shell.lean#L156) · [`gapZ_positive`](Shell.lean#L165)

[`split`](Shell.lean#L180) · [`hopf_split`](Shell.lean#L191) · [`example_two_boundary`](Shell.lean#L202) · [`example_three_hopf`](Shell.lean#L210) · [`square_mod_three`](Shell.lean#L215) · [`divide_square`](Shell.lean#L222)

[`descent`](Shell.lean#L230) · [`six_obstruction`](Shell.lean#L242) · [`example_no_hopf_pair`](Shell.lean#L256)

### Difference

[`forward_iff`](Difference.lean#L16) · [`ray_boundary`](Difference.lean#L36) · [`scale_boundary`](Difference.lean#L39) · [`scale_mixed`](Difference.lean#L43) · [`axis_exists`](Difference.lean#L50) · [`remainder_time`](Difference.lean#L67)

[`remainder_boundary`](Difference.lean#L77) · [`reverse_difference`](Difference.lean#L90) · [`split_difference`](Difference.lean#L97) · [`mixed_sign`](Difference.lean#L110) · [`spacelike_iff`](Difference.lean#L125) · [`paired_example`](Difference.lean#L135)

[`zero_time`](Difference.lean#L142) · [`equal_time_zero`](Difference.lean#L148) · [`mixed_zero_iff`](Difference.lean#L160) · [`different_rays`](Difference.lean#L184) · [`timelike_iff`](Difference.lean#L191) · [`spacelike_rays_iff`](Difference.lean#L214)

### Enclosure

[`mark_read`](Enclosure.lean#L24) · [`read_mark`](Enclosure.lean#L25) · [`boundary_forward`](Enclosure.lean#L27) · [`additive`](Enclosure.lean#L30) · [`homogeneous`](Enclosure.lean#L35) · [`represented`](Enclosure.lean#L40)

[`tests_extend`](Enclosure.lean#L43) · [`tests_iff`](Enclosure.lean#L50) · [`pair_supplied`](Enclosure.lean#L57) · [`same_family`](Enclosure.lean#L62) · [`forced`](Enclosure.lean#L65) · [`joint_iff`](Enclosure.lean#L70)

[`extremal_iff`](Enclosure.lean#L74) · [`pairing_on_shell`](Enclosure.lean#L77) · [`agreeing_axes`](Enclosure.lean#L83)

## Independent checks

The manuscript identifies the additional calibration required to interpret the count as a spatial separation or an elapsed reading. The seven projects together contain 732 distinct named declarations, including six private helpers, after counting the shared Mirror module once.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
