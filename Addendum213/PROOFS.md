# Addendum 213 · Proof index

All names below have the prefix R2D213. Each link opens the source module. The first table gives entry points for every numbered result. The complete list of declarations follows it.

| Manuscript | Lean entry points | Content |
|---|---|---|
| 213.1 | [Scale](R2D213/Scale.lean) · carry | Disjoint sum of the multiplicities carried through successive replacements. |
| 213.2 | [Scale](R2D213/Scale.lean) · agreement_squares, inclusion, no_loss | Agreement count and the equality criterion when the second reading factors through the first. |
| 213.3 | [Binary](R2D213/Binary.lean) · occupancy, total, adjacent, profile_from_ratios, profile_from_endpoint | Subset count, edge double count and unique reconstruction of the profile. |
| 213.4 | [Pairing](R2D213/Pairing.lean) · symmetry, total, zero, zero_pos, peak, area | Finite signed differences and the area when the height at agreement is one. |
| Corollary 213.1 | [Pairing](R2D213/Pairing.lean) · merge_total, merge_zero, merge_strict | The exact change of concentration. The area consequence uses positivity and inversion. |
| 213.5 | [Hill](R2D213/Hill.lean) · interval, physical, unscaled, area, squared | Conditional heat relation. F and a denote the isometric force and shortening-heat coefficient. |
| 213.6 | [Binary](R2D213/Binary.lean) · paired_eq_choose, agreement, sum_squares, paired_total and [Hill](R2D213/Hill.lean) · fair_bin, balanced | Complementation at every bin and the normalization of the central class. |
| 213.7 | [Wallis](R2D213/Wallis.lean) · upper_succ, lower_step, strict_bounds, upper_tendsto and [Hill](R2D213/Hill.lean) · balanced_upper, balanced_bounds, balanced_limit | Exact finite brackets and the limit using Mathlib's Wallis theorem. |
| 213.8 | [Thinning](R2D213/Thinning.lean) · coeff_agreement, pair_split, coeff_branch, thinning | Coefficient extraction and the biased mixture identity. |
| 213.9 | [Recovery](R2D213/Recovery.lean) · strict_mixture, agreement_iff, response_iff | At fixed positive N, one coefficient recovers the binary bias up to exchange, endpoints included. |
| 213.10 | [Bounds](R2D213/Bounds.lean) · weighted and [Arc](R2D213/Arc.lean) · reciprocal_bound, envelope | The finite two-sided estimate from the first and reciprocal moments. |
| 213.11 | [Arc](R2D213/Arc.lean) · agreement_limit, response_limit, square_limit, ratio_limit, semicircle | Pointwise limits at fixed interior bias. |
| Corollary 213.2 | [Hill](R2D213/Hill.lean) · muscle_prediction | The family of positive mechanical calibrations is an explicit eventual hypothesis. |

## Controls and conventions

- [Scale](R2D213/Scale.lean) checks the 6, 4 and 1 counts, the 36 and 70 agreements, and the crossed classifications with exactly equal class sizes.
- [Pairing](R2D213/Pairing.lean) proves the two profiles in §213.13 are distinct even after reflection, yet agree at every signed difference.
- [Controls](R2D213/Controls.lean) proves the uniform-interval alternative, equality of the fair and half-biased responses, and the endpoint ratios and limit.
- In Binary the first summation index is the positive contribution. In Pairing the second index contributes positively. Hill.fair_bin interchanges the sums to make these conventions coincide. The shifted label is N plus the signed difference.
- N counts places in one comparison. The two-copy construction operates on the entire product. No independence of successive time samples is assumed. The thermodynamic interpretation of a particular experimental preparation is outside the proof.

## All audited declarations

### [Arc](R2D213/Arc.lean) · 14

`t_pos`, `complement`, `t_le`, `mixture`, `mirror`, `plus_one`, `reciprocal_bound`, `envelope`, `scaled_bounds`, `agreement_limit`, `response_limit`, `square_limit`, `ratio_limit`, `semicircle`.

### [Binary](R2D213/Binary.lean) · 14

`occupancy`, `total`, `adjacent`, `profile_from_ratios`, `profile_from_endpoint`, `shift`, `complement_second`, `row`, `paired_eq_choose`, `agreement`, `sum_squares`, `paired_total`, `peak`, `reflect_bin`.

### [Bounds](R2D213/Bounds.lean) · 13

`c_pos`, `c_step`, `c_le_one`, `upper_cancel`, `c_lower`, `c_upper`, `tangent`, `tangent_lower`, `tangent_upper`, `pointwise_upper`, `weighted_lower`, `weighted_upper`, `weighted`.

### [Controls](R2D213/Controls.lean) · 7

`uniform_interval`, `uniform_hill`, `endpoint`, `endpoint_response`, `balanced_reference`, `edge_ratio`, `edge_limit`.

### [Hill](R2D213/Hill.lean) · 13

`interval`, `physical`, `unscaled`, `area`, `squared`, `fair_sum`, `fair_bin`, `balanced`, `balanced_alpha`, `balanced_upper`, `balanced_bounds`, `balanced_limit`, `muscle_prediction`.

### [Pairing](R2D213/Pairing.lean) · 22

`bin_total`, `bin_swap`, `bin_zero`, `outside`, `nonneg`, `total_raw`, `total`, `symmetry`, `zero`, `zero_pos`, `row_bound`, `col_bound`, `peak`, `area`, `merge_total`, `merge_zero`, `merge_strict`, `normalized_pair`, `distinct_even_reversed`, `different_means`, `profile_bins`, `same_bins`.

### [Recovery](R2D213/Recovery.lean) · 10

`weight_step`, `average_step`, `shift_lt`, `average_lt`, `center_step_lt`, `strict_mixture`, `t_mem`, `agreement_iff`, `t_iff`, `response_iff`.

### [Scale](R2D213/Scale.lean) · 10

`carry`, `mem_agrees`, `agreement_squares`, `inclusion`, `no_loss`, `six_four_one`, `four_agreements`, `transpose`, `same_sizes`, `crossed`.

### [Thinning](R2D213/Thinning.lean) · 11

`weight_nonneg`, `weight_sum`, `marked`, `mean`, `reciprocal`, `coeff_weight`, `coeff_mirror`, `coeff_agreement`, `pair_split`, `coeff_branch`, `thinning`.

### [Wallis](R2D213/Wallis.lean) · 14

`upper_pos`, `upper_eq_wallis`, `upper_succ`, `lower_step`, `width`, `upper_strict`, `lower_strict`, `nested`, `width_bound`, `upper_tendsto`, `lower_tendsto`, `bounds`, `strict_bounds`, `unique_limit`.
