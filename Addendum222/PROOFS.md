# Addendum 222 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-222-what-is-depth.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

A projection can retain the separate counts of an occupied form while losing their correspondence. In the balanced catalogue the number of compatible divisions determines the magnitude of the missing coordinate. An oriented comparison determines its sign.

## Scope of verification

The project contains 117 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Sufficiency, reclassification and the mixed coefficient | [Replacement](Replacement.lean) |
| Multiplicity at fixed margins and oriented recovery | [Fiber](Fiber.lean) |
| Registered comparisons, finite resolution and mirror ambiguity | [Views](Views.lean) |
| Disparity moments and the two finite examples | [Stereo](Stereo.lean) |
| Parity construction for finite lists of integer stations | [Parallax](Parallax.lean) |
| Reconstruction from more views than occurrences | [Recovery](Recovery.lean) |
| Choice of an additional station for integer endpoint marks | [Adaptive](Adaptive.lean) |
| Minimum ambiguity and equal weighted projections | [Matching](Matching.lean) |

The area limit, the general moment formula, the real spacing estimate and the physical interpretation are derived in the text.

## Source declarations

### Replacement

[`factor_iff`](Replacement.lean#L14) · [`complete`](Replacement.lean#L30) · [`coarsest`](Replacement.lean#L36) · [`involution`](Replacement.lean#L57) · [`interchanged`](Replacement.lean#L59) · [`same_iff`](Replacement.lean#L63)

[`joint`](Replacement.lean#L68) · [`shift`](Replacement.lean#L74) · [`linear_iff`](Replacement.lean#L79) · [`splits`](Replacement.lean#L94) · [`cannot_descend`](Replacement.lean#L104) · [`gap_coefficient`](Replacement.lean#L112)

[`identifies`](Replacement.lean#L118)

### Fiber

[`fac_pos`](Fiber.lean#L13) · [`F_step`](Fiber.lean#L20) · [`cell_pos`](Fiber.lean#L27) · [`cell_even`](Fiber.lean#L30) · [`pair_step`](Fiber.lean#L35) · [`block_pos`](Fiber.lean#L61)

[`block_even`](Fiber.lean#L64) · [`block_step`](Fiber.lean#L70) · [`denom_cells`](Fiber.lean#L80) · [`denom_even`](Fiber.lean#L92) · [`denom_step`](Fiber.lean#L99) · [`denom_strict_nonneg`](Fiber.lean#L106)

[`valid_mirror`](Fiber.lean#L127) · [`valid_abs`](Fiber.lean#L131) · [`denom_strict`](Fiber.lean#L139) · [`denom_same_iff`](Fiber.lean#L146) · [`W_pos`](Fiber.lean#L167) · [`W_flip`](Fiber.lean#L174)

[`W_strict`](Fiber.lean#L181) · [`W_same_iff`](Fiber.lean#L190) · [`sign_pos`](Fiber.lean#L204) · [`sign_neg`](Fiber.lean#L211) · [`sign_zero`](Fiber.lean#L218) · [`signed_injective`](Fiber.lean#L234)

### Views

[`residual`](Views.lean#L32) · [`registered`](Views.lean#L35) · [`recovers_iff`](Views.lean#L43) · [`mirror_fits`](Views.lean#L54) · [`mirror`](Views.lean#L60) · [`opposed_views`](Views.lean#L63)

[`calibrated`](Views.lean#L70) · [`two_squares`](Views.lean#L81) · [`three_squares`](Views.lean#L85) · [`mixed`](Views.lean#L90) · [`offset`](Views.lean#L103) · [`residue`](Views.lean#L110)

[`resolution`](Views.lean#L118) · [`resolution_sharp`](Views.lean#L126) · [`row_bound`](Views.lean#L132) · [`short_view`](Views.lean#L138) · [`one_view_iff`](Views.lean#L148) · [`fine_view`](Views.lean#L161)

### Stereo

[`sum_perm`](Stereo.lean#L29) · [`moment_perm`](Stereo.lean#L36) · [`disparity_total`](Stereo.lean#L39) · [`ends_determine_total`](Stereo.lean#L47) · [`single_line`](Stereo.lean#L51) · [`second_moment`](Stereo.lean#L59)

[`moment_iff`](Stereo.lean#L73) · [`three_determine_square_sum`](Stereo.lean#L88) · [`exchange`](Stereo.lean#L95) · [`distinct_pairings`](Stereo.lean#L103) · [`pair_example`](Stereo.lean#L114) · [`three_views_agree`](Stereo.lean#L125)

[`three_disparities`](Stereo.lean#L132) · [`three_insufficient`](Stereo.lean#L138)

### Parallax

[`shift_read`](Parallax.lean#L22) · [`shifted_view`](Parallax.lean#L27) · [`shift_invisible`](Parallax.lean#L34) · [`view_append`](Parallax.lean#L54) · [`agree_here`](Parallax.lean#L57) · [`agree_preserved`](Parallax.lean#L61)

[`agree_all`](Parallax.lean#L68) · [`size_sum`](Parallax.lean#L79) · [`sizes`](Parallax.lean#L87) · [`base_even`](Parallax.lean#L98) · [`lower_bounds`](Parallax.lean#L104) · [`positive`](Parallax.lean#L125)

[`distinct_disparities`](Parallax.lean#L134) · [`different_scenes`](Parallax.lean#L143) · [`ambiguity`](Parallax.lean#L151)

### Recovery

[`cover_bound`](Recovery.lean#L19) · [`membership`](Recovery.lean#L53) · [`recover`](Recovery.lean#L69) · [`registered`](Recovery.lean#L99) · [`affine_separates`](Recovery.lean#L109) · [`affine_recovery`](Recovery.lean#L114)

[`pair_ambiguity`](Recovery.lean#L124) · [`triple_ambiguity`](Recovery.lean#L133) · [`positive_disparities`](Recovery.lean#L139)

### Adaptive

[`dominant`](Adaptive.lean#L12) · [`recover`](Adaptive.lean#L22) · [`decoder`](Adaptive.lean#L34) · [`read_back`](Adaptive.lean#L51) · [`unsorted`](Adaptive.lean#L59) · [`station`](Adaptive.lean#L65)

### Matching

[`registered`](Matching.lean#L27) · [`match_one`](Matching.lean#L33) · [`unique_key`](Matching.lean#L38) · [`distinct_length`](Matching.lean#L47) · [`residual_four`](Matching.lean#L66) · [`erase_match`](Matching.lean#L96)

[`small_unique`](Matching.lean#L105) · [`same_tag`](Matching.lean#L139) · [`two_same`](Matching.lean#L155) · [`pair_legal`](Matching.lean#L160) · [`pair_weights`](Matching.lean#L165) · [`pairs_tagged`](Matching.lean#L169)

[`three_same`](Matching.lean#L177) · [`different`](Matching.lean#L181) · [`cube_legal`](Matching.lean#L184) · [`cube_weights`](Matching.lean#L189) · [`cube_tagged`](Matching.lean#L193) · [`joint_separates`](Matching.lean#L202)

## Independent checks

The finite checks include 714 scenes on a nine-pair grid. The area limit and the calibration of a physical viewpoint are developed in the manuscript.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
