# Proof map for Addendum 236

[Manuscript](text/addendum-236-the-angular-form-of-an-atomic-orbital.md) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

The integer parameters A and B represent the cap and its complement before division by their sum. In Contrasts, the output index j is ℓ − m. The functions `F` and `G` are the two unnormalized coefficients U and V of (236.15). The theorem `normalize` sums their products to (A+B) raised to twice the angular order. The theorems `mass_nonneg`, `opposite_mass` and `equal_opposites` identify the nonnegative weights, including the two poles.

The polynomial comparisons in Partition take their directional shares as inputs. The cap calibration, real extension, differentiation, identification with spherical harmonics and comparison with the manganese spectra are given in the manuscript.

Each row gives the source line of the named theorem and the part of the argument it supports. The [complete index](verification/theorems.csv) records its dependencies.

## [Partition.lean](Partition.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §236.2 | Equality of ordered labels and the total pair count. | [`samePairs_dot` (19)](Partition.lean#L19), [`total` (28)](Partition.lean#L28), [`ordered_agreement` (38)](Partition.lean#L38) |
| §§236.2–4 | Complementary counts, diagonal contrasts and simultaneous equality. | [`split` (50)](Partition.lean#L50), [`excess` (58)](Partition.lean#L58), [`contrast` (65)](Partition.lean#L65), [`sq_nonneg` (72)](Partition.lean#L72), [`sq_zero` (79)](Partition.lean#L79), [`axial_zero` (82)](Partition.lean#L82), [`both_zero` (87)](Partition.lean#L87), [`minimum` (96)](Partition.lean#L96), [`ordered_minimum` (108)](Partition.lean#L108) |
| §236.4 | Bounds and two distinct directions on the magic cone. | [`mixed_thirds` (117)](Partition.lean#L117), [`cone_gap` (128)](Partition.lean#L128), [`cone_bound` (146)](Partition.lean#L146), [`two_rays` (157)](Partition.lean#L157) |
| §§236.3–5 | Five contributions, axial cancellation and both scan identities. | [`cap_projection` (175)](Partition.lean#L175), [`five_sum` (187)](Partition.lean#L187), [`axial_magic` (194)](Partition.lean#L194), [`magic_five` (204)](Partition.lean#L204), [`magic_example` (215)](Partition.lean#L215), [`two_scans` (222)](Partition.lean#L222), [`cone_azimuth` (233)](Partition.lean#L233) |
| §236.6 | Polynomial increment used at the first cap maximum. | [`cap_increment` (253)](Partition.lean#L253) |

## [Contrasts.lean](Contrasts.lean)

| Section | Finite result | Named theorem and source line |
|:---|:---|:---|
| §236.8 | Composition of two binary tables and the sum in (236.17). | [`back_step` (29)](Contrasts.lean#L29), [`linear` (38)](Contrasts.lean#L38), [`scale` (62)](Contrasts.lean#L62), [`row_congr` (66)](Contrasts.lean#L66), [`compose` (86)](Contrasts.lean#L86), [`sweep_probe` (120)](Contrasts.lean#L120), [`row_sweep` (132)](Contrasts.lean#L132), [`normalize` (154)](Contrasts.lean#L154) |
| §236.8 | Reciprocity under reversal of the two counts. | [`words_linear` (178)](Contrasts.lean#L178), [`joined_step` (194)](Contrasts.lean#L194), [`transpose_words` (208)](Contrasts.lean#L208), [`words_congr` (217)](Contrasts.lean#L217), [`select` (229)](Contrasts.lean#L229), [`reciprocity` (242)](Contrasts.lean#L242) |
| §236.8 | Signs and complementary indices in (236.16). | [`front_scale` (251)](Contrasts.lean#L251), [`back_scale` (254)](Contrasts.lean#L254), [`square_ratio` (260)](Contrasts.lean#L260), [`front_flip` (294)](Contrasts.lean#L294), [`flip_row` (300)](Contrasts.lean#L300), [`opposite_order` (320)](Contrasts.lean#L320) |
| §236.8 | Binomial factors and nonnegativity for interior shares. | [`count_pascal` (334)](Contrasts.lean#L334), [`count_left` (341)](Contrasts.lean#L341), [`count_nonneg` (360)](Contrasts.lean#L360), [`count_pos` (368)](Contrasts.lean#L368), [`probe_scale` (380)](Contrasts.lean#L380), [`square_mass` (385)](Contrasts.lean#L385), [`interior_nonneg` (399)](Contrasts.lean#L399) |
| §236.8 | Endpoints, nonnegative masses and the absolute product in (236.14). | [`first_support` (416)](Contrasts.lean#L416), [`second_support` (431)](Contrasts.lean#L431), [`sign_pair` (446)](Contrasts.lean#L446), [`center_square` (453)](Contrasts.lean#L453), [`missing_order` (460)](Contrasts.lean#L460), [`polar_support` (468)](Contrasts.lean#L468), [`mass_nonneg` (486)](Contrasts.lean#L486), [`abs_sign` (499)](Contrasts.lean#L499), [`opposite_mass` (507)](Contrasts.lean#L507) |
| §§236.7–9 | Finite binomial expansion, equal counts and symmetry of opposite weights. | [`two_counts` (526)](Contrasts.lean#L526), [`word_expansion` (547)](Contrasts.lean#L547), [`words_comm` (569)](Contrasts.lean#L569), [`count_complement` (577)](Contrasts.lean#L577), [`sweep_congr` (585)](Contrasts.lean#L585), [`forward_expansion` (592)](Contrasts.lean#L592), [`axial_expansion` (614)](Contrasts.lean#L614), [`equal_opposites` (623)](Contrasts.lean#L623) |
