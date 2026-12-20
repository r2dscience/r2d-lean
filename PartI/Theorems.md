# Theorem index

Public theorem statements in the 79 source modules. Each link points to the start of its declaration. All names have prefix `R2D.PartI.`. The last column reports the transitive logical dependencies collected in Lean.

P means propositional extensionality, Q means quotient soundness, and C means classical choice. A dash indicates no axiom dependencies.

## Boundary

| Declaration | Line | Dependencies |
|---|---:|---|
| [`partition_count`](R2DPartI/Boundary.lean#L33) | 33 | P Q C |
| [`Boundary.classification_equivalence`](R2DPartI/Boundary.lean#L49) | 49 | — |
| [`Boundary.unique_class`](R2DPartI/Boundary.lean#L53) | 53 | — |
| [`Boundary.disjoint_classes`](R2DPartI/Boundary.lean#L57) | 57 | — |
| [`Boundary.readable_changes_joint`](R2DPartI/Boundary.lean#L66) | 66 | — |
| [`Boundary.permutes_fiber`](R2DPartI/Boundary.lean#L71) | 71 | Q |
| [`Boundary.W_positive_iff`](R2DPartI/Boundary.lean#L89) | 89 | P Q C |
| [`Boundary.relabel`](R2DPartI/Boundary.lean#L96) | 96 | P Q C |
| [`Boundary.unrestricted_W`](R2DPartI/Boundary.lean#L102) | 102 | P Q C |
| [`Boundary.theta_eq_sum`](R2DPartI/Boundary.lean#L109) | 109 | P Q C |
| [`Boundary.theta_all`](R2DPartI/Boundary.lean#L112) | 112 | P Q C |
| [`Boundary.theta_restricted`](R2DPartI/Boundary.lean#L116) | 116 | P Q C |
| [`Boundary.theta_full_iff`](R2DPartI/Boundary.lean#L120) | 120 | P Q C |
| [`Boundary.compatible_product`](R2DPartI/Boundary.lean#L128) | 128 | P Q C |
| [`Boundary.compatible_le_product`](R2DPartI/Boundary.lean#L135) | 135 | P Q C |
| [`Boundary.Realization.nu_total`](R2DPartI/Boundary.lean#L164) | 164 | P Q C |
| [`Boundary.Realization.occupancy_total`](R2DPartI/Boundary.lean#L168) | 168 | P Q C |
| [`Boundary.Realization.nu_requires_possible`](R2DPartI/Boundary.lean#L171) | 171 | P Q C |
| [`Boundary.Realization.occupancy_requires_possible`](R2DPartI/Boundary.lean#L176) | 176 | P Q C |
| [`Boundary.Realization.native_invariant`](R2DPartI/Boundary.lean#L185) | 185 | P Q C |
| [`Indexed.states_distinct`](R2DPartI/Boundary.lean#L201) | 201 | — |
| [`Indexed.counts_distinct`](R2DPartI/Boundary.lean#L212) | 212 | P Q C |
| [`Indexed.equal_numbers_distinct_counts`](R2DPartI/Boundary.lean#L217) | 217 | P Q C |

## Carry

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Carry.representative`](R2DPartI/Carry.lean#L28) | 28 | — |
| [`Carry.representative_carry`](R2DPartI/Carry.lean#L45) | 45 | — |
| [`Carry.two_in_fiber`](R2DPartI/Carry.lean#L51) | 51 | — |
| [`Carry.no_path_recovery`](R2DPartI/Carry.lean#L59) | 59 | — |
| [`Carry.determines_iff`](R2DPartI/Carry.lean#L74) | 74 | C |
| [`Carry.bare_entry_iff`](R2DPartI/Carry.lean#L89) | 89 | P C |
| [`Carry.retained_iff`](R2DPartI/Carry.lean#L104) | 104 | P C |
| [`Carry.no_path_on_attained`](R2DPartI/Carry.lean#L118) | 118 | — |
| [`Carry.Example.mark_survives`](R2DPartI/Carry.lean#L136) | 136 | — |
| [`Carry.Example.path_lost`](R2DPartI/Carry.lean#L143) | 143 | — |
| [`Carry.Example.peer_alone_insufficient`](R2DPartI/Carry.lean#L159) | 159 | P C |

## CoinBoundary

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CoinBoundary.count_unique`](R2DPartI/CoinBoundary.lean#L25) | 25 | P Q |
| [`CoinBoundary.native`](R2DPartI/CoinBoundary.lean#L29) | 29 | P Q C |
| [`CoinBoundary.native_card`](R2DPartI/CoinBoundary.lean#L34) | 34 | P Q C |
| [`CoinBoundary.partition`](R2DPartI/CoinBoundary.lean#L45) | 45 | P Q C |
| [`CoinBoundary.conditional_slice`](R2DPartI/CoinBoundary.lean#L61) | 61 | P Q C |
| [`CoinBoundary.extension_exact`](R2DPartI/CoinBoundary.lean#L70) | 70 | P Q C |
| [`CoinBoundary.whole_card`](R2DPartI/CoinBoundary.lean#L77) | 77 | P Q C |
| [`CoinBoundary.reconstruct_from_possibility`](R2DPartI/CoinBoundary.lean#L86) | 86 | P Q C |
| [`CoinBoundary.ratio_of_cross`](R2DPartI/CoinBoundary.lean#L98) | 98 | P Q C |
| [`CoinBoundary.log_direction`](R2DPartI/CoinBoundary.lean#L105) | 105 | P Q C |
| [`CoinBoundary.at_sixty`](R2DPartI/CoinBoundary.lean#L122) | 122 | P Q C |
| [`CoinBoundary.at_sixty_then_forty`](R2DPartI/CoinBoundary.lean#L133) | 133 | P Q C |

## Coins

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Coins.classify_onto`](R2DPartI/Coins.lean#L27) | 27 | P Q C |
| [`Coins.W_fiber`](R2DPartI/Coins.lean#L37) | 37 | P Q C |
| [`Coins.W_eq_choose`](R2DPartI/Coins.lean#L46) | 46 | P Q C |
| [`Coins.W_pos`](R2DPartI/Coins.lean#L49) | 49 | P Q C |
| [`Coins.native_total`](R2DPartI/Coins.lean#L52) | 52 | P Q C |
| [`Coins.ten_coins`](R2DPartI/Coins.lean#L56) | 56 | P Q C |
| [`Coins.change_peer`](R2DPartI/Coins.lean#L63) | 63 | P Q C |
| [`Coins.source_unresolved`](R2DPartI/Coins.lean#L68) | 68 | P Q C |
| [`Coins.native_ratio`](R2DPartI/Coins.lean#L77) | 77 | P Q C |
| [`Coins.compose_eq_choose`](R2DPartI/Coins.lean#L89) | 89 | P Q C |
| [`Coins.composed_total`](R2DPartI/Coins.lean#L96) | 96 | P Q C |
| [`Coins.ten_landscapes`](R2DPartI/Coins.lean#L100) | 100 | P Q C |
| [`Coins.extension_eq_choose`](R2DPartI/Coins.lean#L109) | 109 | P Q C |
| [`Coins.extension_pos`](R2DPartI/Coins.lean#L113) | 113 | P Q C |
| [`Coins.slice_pos`](R2DPartI/Coins.lean#L122) | 122 | P Q C |
| [`Coins.uniform_extensions`](R2DPartI/Coins.lean#L129) | 129 | P Q C |
| [`Coins.extension_ratio`](R2DPartI/Coins.lean#L140) | 140 | P Q C |
| [`Coins.reconstruction`](R2DPartI/Coins.lean#L148) | 148 | P Q C |
| [`Coins.slice_ratio`](R2DPartI/Coins.lean#L167) | 167 | P Q C |
| [`Coins.slice_rises_iff`](R2DPartI/Coins.lean#L175) | 175 | P Q C |
| [`Coins.native_five_six`](R2DPartI/Coins.lean#L196) | 196 | P Q C |
| [`Coins.forward_extension`](R2DPartI/Coins.lean#L199) | 199 | P Q C |
| [`Coins.forward_slice`](R2DPartI/Coins.lean#L202) | 202 | P Q C |
| [`Coins.reversal`](R2DPartI/Coins.lean#L206) | 206 | P Q C |
| [`Coins.ten_reconstruction`](R2DPartI/Coins.lean#L214) | 214 | P Q C |
| [`Coins.return_extension`](R2DPartI/Coins.lean#L219) | 219 | P Q C |
| [`Coins.changed_closure`](R2DPartI/Coins.lean#L229) | 229 | P Q C |
| [`Coins.closure_positive`](R2DPartI/Coins.lean#L234) | 234 | P Q C |
| [`Coins.open_path`](R2DPartI/Coins.lean#L243) | 243 | P Q C |
| [`Coins.overlap_five_six`](R2DPartI/Coins.lean#L257) | 257 | P Q C |
| [`Coins.extension_threshold`](R2DPartI/Coins.lean#L266) | 266 | P Q C |
| [`Coins.slice_threshold`](R2DPartI/Coins.lean#L275) | 275 | P Q C |
| [`Coins.crossover_54_55`](R2DPartI/Coins.lean#L289) | 289 | P Q C |

## Compatibility

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Compatibility.classified_partition`](R2DPartI/Compatibility.lean#L27) | 27 | — |
| [`Compatibility.conditional_pos`](R2DPartI/Compatibility.lean#L31) | 31 | P Q C |
| [`Compatibility.incidence_sum`](R2DPartI/Compatibility.lean#L38) | 38 | P Q C |
| [`Compatibility.reconstruction`](R2DPartI/Compatibility.lean#L44) | 44 | P Q C |
| [`Compatibility.overlap`](R2DPartI/Compatibility.lean#L56) | 56 | P Q C |
| [`Compatibility.extension_mean`](R2DPartI/Compatibility.lean#L73) | 73 | P Q C |
| [`Compatibility.uniform_per_representative`](R2DPartI/Compatibility.lean#L79) | 79 | P Q C |
| [`Compatibility.reconstruction_support`](R2DPartI/Compatibility.lean#L90) | 90 | P Q C |
| [`Compatibility.reconstruction_all`](R2DPartI/Compatibility.lean#L109) | 109 | P Q C |
| [`Compatibility.direction`](R2DPartI/Compatibility.lean#L117) | 117 | P Q C |

## Composition

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Composition.sum_products`](R2DPartI/Composition.lean#L46) | 46 | P Q C |
| [`Composition.total`](R2DPartI/Composition.lean#L53) | 53 | P Q C |
| [`Composition.filtered`](R2DPartI/Composition.lean#L58) | 58 | P Q C |
| [`Composition.full`](R2DPartI/Composition.lean#L65) | 65 | P Q C |
| [`Composition.restricted`](R2DPartI/Composition.lean#L73) | 73 | P Q C |

## Identity

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Identity.exchange`](R2DPartI/Identity.lean#L22) | 22 | P Q C |
| [`Identity.fixed_iff_unique`](R2DPartI/Identity.lean#L34) | 34 | P Q C |
| [`Identity.fixed_iff_one`](R2DPartI/Identity.lean#L45) | 45 | P Q C |
| [`Identity.no_invariant_choice`](R2DPartI/Identity.lean#L57) | 57 | P Q C |

## Limits

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Limits.coherent_iff`](R2DPartI/Limits.lean#L22) | 22 | P |
| [`Limits.Resolution.incompatible`](R2DPartI/Limits.lean#L50) | 50 | P Q C |
| [`Limits.imbalance_family`](R2DPartI/Limits.lean#L59) | 59 | P Q C |
| [`Limits.divergence_insufficient`](R2DPartI/Limits.lean#L72) | 72 | P Q C |
| [`Limits.adjacent_above_iff`](R2DPartI/Limits.lean#L97) | 97 | P Q |
| [`Limits.no_lower`](R2DPartI/Limits.lean#L106) | 106 | P |
| [`Limits.open_has_no_closed_reading`](R2DPartI/Limits.lean#L111) | 111 | — |

## Readings

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Readings.log_composition`](R2DPartI/Readings.lean#L31) | 31 | P Q C |
| [`Readings.possibility_sub`](R2DPartI/Readings.lean#L37) | 37 | P Q C |
| [`Readings.deltaP_ratio`](R2DPartI/Readings.lean#L41) | 41 | P Q C |
| [`Readings.directional_identity`](R2DPartI/Readings.lean#L46) | 46 | P Q C |
| [`Readings.uniform_iff`](R2DPartI/Readings.lean#L55) | 55 | P Q C |
| [`Readings.deltaP_pos_iff`](R2DPartI/Readings.lean#L62) | 62 | P Q C |
| [`Readings.compatible_recovered`](R2DPartI/Readings.lean#L67) | 67 | P Q C |
| [`Readings.reconstruct`](R2DPartI/Readings.lean#L74) | 74 | P Q C |
| [`Readings.telescope_ratio`](R2DPartI/Readings.lean#L85) | 85 | P Q C |
| [`Readings.native_closure`](R2DPartI/Readings.lean#L98) | 98 | P Q C |
| [`Readings.list_closure`](R2DPartI/Readings.lean#L118) | 118 | P Q C |
| [`Readings.asymmetric_ratio`](R2DPartI/Readings.lean#L136) | 136 | P Q C |
| [`Readings.possibility_closes_iff`](R2DPartI/Readings.lean#L144) | 144 | P Q C |
| [`Readings.asymmetric_witness`](R2DPartI/Readings.lean#L155) | 155 | P Q C |
| [`Readings.oriented_efficiency`](R2DPartI/Readings.lean#L170) | 170 | P Q C |
| [`Readings.loss_ratio`](R2DPartI/Readings.lean#L174) | 174 | P Q C |
| [`Readings.occurrence_loss`](R2DPartI/Readings.lean#L181) | 181 | P Q C |
| [`Readings.imbalance_product`](R2DPartI/Readings.lean#L208) | 208 | P Q C |
| [`Readings.common_domain_ratio`](R2DPartI/Readings.lean#L220) | 220 | P Q C |
| [`Readings.imbalance_common_domain`](R2DPartI/Readings.lean#L228) | 228 | P Q C |

## Realization

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Realization.constrained_occupancy`](R2DPartI/Realization.lean#L39) | 39 | P Q C |
| [`Realization.fixed_occurrence`](R2DPartI/Realization.lean#L45) | 45 | P Q C |
| [`Realization.occupancy_residual`](R2DPartI/Realization.lean#L53) | 53 | P Q C |
| [`Realization.occupancy_bound`](R2DPartI/Realization.lean#L58) | 58 | P Q C |
| [`Realization.occupancy_ratio_bounds`](R2DPartI/Realization.lean#L67) | 67 | P Q C |
| [`Realization.mode_exchange`](R2DPartI/Realization.lean#L89) | 89 | P Q C |
| [`Realization.mode_exchange_bound`](R2DPartI/Realization.lean#L94) | 94 | P Q C |
| [`Realization.factor_product`](R2DPartI/Realization.lean#L109) | 109 | P Q C |
| [`Realization.factor_bounds`](R2DPartI/Realization.lean#L115) | 115 | P Q C |
| [`Realization.efficiency_and_loss`](R2DPartI/Realization.lean#L125) | 125 | P Q C |
| [`Realization.native_return_with_loss`](R2DPartI/Realization.lean#L138) | 138 | P Q C |
| [`Realization.weighted_iff`](R2DPartI/Realization.lean#L156) | 156 | P Q C |
| [`Realization.zero_productive`](R2DPartI/Realization.lean#L164) | 164 | P Q C |
| [`Realization.zero_productive_witness`](R2DPartI/Realization.lean#L173) | 173 | P Q C |
| [`Realization.representative_invariance`](R2DPartI/Realization.lean#L178) | 178 | P Q C |
| [`Realization.normalized_relation`](R2DPartI/Realization.lean#L184) | 184 | P Q C |
| [`Realization.background_sign`](R2DPartI/Realization.lean#L196) | 196 | P Q C |
| [`Realization.finite_background`](R2DPartI/Realization.lean#L210) | 210 | P Q C |
| [`Realization.background_cross_product`](R2DPartI/Realization.lean#L218) | 218 | P Q C |
| [`Realization.stable_compatibility`](R2DPartI/Realization.lean#L237) | 237 | — |
| [`Realization.stable_pair_witness`](R2DPartI/Realization.lean#L245) | 245 | — |
| [`Realization.local_background`](R2DPartI/Realization.lean#L255) | 255 | P Q C |

## Returns

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Returns.reversal`](R2DPartI/Returns.lean#L34) | 34 | P Q C |
| [`Returns.opposed_retention`](R2DPartI/Returns.lean#L46) | 46 | P Q C |
| [`Returns.cancellation_iff`](R2DPartI/Returns.lean#L52) | 52 | P Q C |
| [`Returns.unequal_retention`](R2DPartI/Returns.lean#L59) | 59 | P Q C |
| [`Returns.closure_iff`](R2DPartI/Returns.lean#L83) | 83 | P |
| [`Returns.closure_depends_on_relation`](R2DPartI/Returns.lean#L95) | 95 | P |
| [`Returns.accumulated_asymmetry`](R2DPartI/Returns.lean#L109) | 109 | P Q C |
| [`Returns.complete_retention`](R2DPartI/Returns.lean#L117) | 117 | P Q C |
| [`Returns.recurrence_partition`](R2DPartI/Returns.lean#L131) | 131 | P Q C |
| [`Returns.continuation_counts`](R2DPartI/Returns.lean#L139) | 139 | P Q C |

## Support

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Support.token_count`](R2DPartI/Support.lean#L23) | 23 | P Q C |
| [`Support.assign`](R2DPartI/Support.lean#L38) | 38 | P Q C |
| [`Support.histograms_iff`](R2DPartI/Support.lean#L50) | 50 | P Q C |
| [`Support.mode_log`](R2DPartI/Support.lean#L65) | 65 | P Q C |
| [`Support.occupancy_from_counts`](R2DPartI/Support.lean#L78) | 78 | P Q C |
| [`Support.five_each`](R2DPartI/Support.lean#L101) | 101 | P Q C |
| [`Support.background_example`](R2DPartI/Support.lean#L106) | 106 | P Q C |

## ReplacementBalance

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ReplacementBalance.gap_sum`](R2DPartI/ReplacementBalance.lean#L25) | 25 | P Q C |
| [`ReplacementBalance.free_iff`](R2DPartI/ReplacementBalance.lean#L37) | 37 | P Q C |
| [`ReplacementBalance.repeat_gap`](R2DPartI/ReplacementBalance.lean#L49) | 49 | P Q C |
| [`ReplacementBalance.repeat_ratio`](R2DPartI/ReplacementBalance.lean#L56) | 56 | P Q C |
| [`ReplacementBalance.telescope`](R2DPartI/ReplacementBalance.lean#L75) | 75 | P Q C |
| [`ReplacementBalance.balance_on_return`](R2DPartI/ReplacementBalance.lean#L85) | 85 | P Q C |
| [`ReplacementBalance.bounded_gap`](R2DPartI/ReplacementBalance.lean#L90) | 90 | P Q C |
| [`ReplacementBalance.proportional_of_gap`](R2DPartI/ReplacementBalance.lean#L108) | 108 | P Q C |

## Adjacent

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Adjacent.gap`](R2DPartI/Adjacent.lean#L26) | 26 | P Q C |
| [`Adjacent.exact_iff`](R2DPartI/Adjacent.lean#L33) | 33 | P Q C |
| [`Adjacent.approx_of_two`](R2DPartI/Adjacent.lean#L39) | 39 | P Q C |
| [`Adjacent.exact_of_two`](R2DPartI/Adjacent.lean#L45) | 45 | P Q C |
| [`Adjacent.projection`](R2DPartI/Adjacent.lean#L55) | 55 | P Q C |
| [`Adjacent.no_retention`](R2DPartI/Adjacent.lean#L66) | 66 | P Q C |
| [`Adjacent.with_retention`](R2DPartI/Adjacent.lean#L78) | 78 | P Q C |

## RealizationExamples

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RealizationExamples.same_size`](R2DPartI/RealizationExamples.lean#L25) | 25 | — |
| [`RealizationExamples.shift_persistent`](R2DPartI/RealizationExamples.lean#L28) | 28 | P Q C |
| [`RealizationExamples.log_gap`](R2DPartI/RealizationExamples.lean#L36) | 36 | P Q C |
| [`RealizationExamples.origin_balance`](R2DPartI/RealizationExamples.lean#L43) | 43 | P Q |
| [`RealizationExamples.full_coverage`](R2DPartI/RealizationExamples.lean#L86) | 86 | — |
| [`RealizationExamples.totals`](R2DPartI/RealizationExamples.lean#L90) | 90 | — |
| [`RealizationExamples.both`](R2DPartI/RealizationExamples.lean#L93) | 93 | P Q C |
| [`RealizationExamples.occurrence_without_occupancy`](R2DPartI/RealizationExamples.lean#L97) | 97 | P Q C |
| [`RealizationExamples.occupancy_without_occurrence`](R2DPartI/RealizationExamples.lean#L103) | 103 | P Q C |

## Inherited

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Inherited.push_one`](R2DPartI/Inherited.lean#L28) | 28 | P Q C |
| [`Inherited.push_comp`](R2DPartI/Inherited.lean#L35) | 35 | P Q C |
| [`Inherited.inherited_count`](R2DPartI/Inherited.lean#L57) | 57 | P Q C |
| [`Inherited.fixed_iff`](R2DPartI/Inherited.lean#L70) | 70 | P Q C |
| [`Inherited.common_count`](R2DPartI/Inherited.lean#L84) | 84 | P Q C |
| [`Inherited.common_preserves`](R2DPartI/Inherited.lean#L89) | 89 | P Q C |
| [`Inherited.singleton_count`](R2DPartI/Inherited.lean#L94) | 94 | P Q C |
| [`Inherited.singleton_iff`](R2DPartI/Inherited.lean#L98) | 98 | P Q C |
| [`Inherited.every_iff`](R2DPartI/Inherited.lean#L114) | 114 | P Q C |
| [`Inherited.covered_iff`](R2DPartI/Inherited.lean#L124) | 124 | P Q C |
| [`Inherited.lift_equal`](R2DPartI/Inherited.lean#L140) | 140 | P Q C |
| [`Inherited.transitive_suffices`](R2DPartI/Inherited.lean#L150) | 150 | P Q C |

## Survival

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Survival.unique_weight`](R2DPartI/Survival.lean#L23) | 23 | P Q C |
| [`Survival.readable`](R2DPartI/Survival.lean#L36) | 36 | P Q C |
| [`Survival.extension_ratio_iff`](R2DPartI/Survival.lean#L49) | 49 | P Q C |
| [`Survival.four_positions`](R2DPartI/Survival.lean#L89) | 89 | P Q C |

## CarryExample

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CarryExample.admitted`](R2DPartI/CarryExample.lean#L32) | 32 | P |
| [`CarryExample.return_to_zero`](R2DPartI/CarryExample.lean#L37) | 37 | P |
| [`CarryExample.middle_trip`](R2DPartI/CarryExample.lean#L46) | 46 | P |
| [`CarryExample.distinct`](R2DPartI/CarryExample.lean#L48) | 48 | P |
| [`CarryExample.exhaustive`](R2DPartI/CarryExample.lean#L54) | 54 | P |
| [`CarryExample.full_cover`](R2DPartI/CarryExample.lean#L59) | 59 | P |
| [`CarryExample.observed`](R2DPartI/CarryExample.lean#L67) | 67 | P |
| [`CarryExample.survives`](R2DPartI/CarryExample.lean#L76) | 76 | P C |
| [`CarryExample.trip_lost`](R2DPartI/CarryExample.lean#L82) | 82 | P |
| [`CarryExample.attained`](R2DPartI/CarryExample.lean#L93) | 93 | P |
| [`CarryExample.future_survives`](R2DPartI/CarryExample.lean#L105) | 105 | P C |
| [`CarryExample.two_continuations`](R2DPartI/CarryExample.lean#L111) | 111 | P Q C |
| [`CarryExample.one_per_target`](R2DPartI/CarryExample.lean#L116) | 116 | P Q C |
| [`CarryExample.six_pairs`](R2DPartI/CarryExample.lean#L126) | 126 | P Q C |
| [`CarryExample.counts`](R2DPartI/CarryExample.lean#L143) | 143 | P Q C |
| [`CarryExample.changed_ratio`](R2DPartI/CarryExample.lean#L149) | 149 | P Q C |
| [`CarryExample.inherited`](R2DPartI/CarryExample.lean#L158) | 158 | P Q C |
| [`CarryExample.same_edges`](R2DPartI/CarryExample.lean#L175) | 175 | P Q C |
| [`CarryExample.cycle_counts`](R2DPartI/CarryExample.lean#L181) | 181 | P |

## Divisions

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Divisions.enumeration`](R2DPartI/Divisions.lean#L47) | 47 | P |
| [`Divisions.later_iff`](R2DPartI/Divisions.lean#L49) | 49 | P Q |
| [`Divisions.exhaustive`](R2DPartI/Divisions.lean#L60) | 60 | P Q |
| [`Divisions.sixteen`](R2DPartI/Divisions.lean#L74) | 74 | — |

## CutBalance

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CutBalance.matrix`](R2DPartI/CutBalance.lean#L34) | 34 | P Q |
| [`CutBalance.all_once`](R2DPartI/CutBalance.lean#L52) | 52 | P Q |
| [`CutBalance.imbalance`](R2DPartI/CutBalance.lean#L58) | 58 | P Q |
| [`CutBalance.no_full_support`](R2DPartI/CutBalance.lean#L63) | 63 | P Q |
| [`CutBalance.classification`](R2DPartI/CutBalance.lean#L96) | 96 | P Q |
| [`CutBalance.balance_iff`](R2DPartI/CutBalance.lean#L136) | 136 | P Q |
| [`CutBalance.two_equal_readings`](R2DPartI/CutBalance.lean#L160) | 160 | P Q |
| [`CutBalance.realize`](R2DPartI/CutBalance.lean#L172) | 172 | P Q |
| [`CutBalance.total_formula`](R2DPartI/CutBalance.lean#L184) | 184 | P Q |
| [`CutBalance.minimum`](R2DPartI/CutBalance.lean#L192) | 192 | P Q |
| [`CutBalance.near_balance`](R2DPartI/CutBalance.lean#L205) | 205 | P Q |
| [`CutBalance.proportional_iff`](R2DPartI/CutBalance.lean#L225) | 225 | P Q |

## ReturnCriterion

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ReturnCriterion.join`](R2DPartI/ReturnCriterion.lean#L25) | 25 | — |
| [`ReturnCriterion.repeat_return`](R2DPartI/ReturnCriterion.lean#L32) | 32 | — |
| [`ReturnCriterion.discrepancy_append`](R2DPartI/ReturnCriterion.lean#L42) | 42 | P Q C |
| [`ReturnCriterion.repeated_gap`](R2DPartI/ReturnCriterion.lean#L49) | 49 | P Q C |
| [`ReturnCriterion.unbounded_of_unbalanced`](R2DPartI/ReturnCriterion.lean#L59) | 59 | P Q C |
| [`ReturnCriterion.same_gap`](R2DPartI/ReturnCriterion.lean#L80) | 80 | P Q C |
| [`ReturnCriterion.balanced_iff_potential`](R2DPartI/ReturnCriterion.lean#L90) | 90 | P Q C |
| [`ReturnCriterion.balanced_iff_bounded`](R2DPartI/ReturnCriterion.lean#L119) | 119 | P Q C |

## Convergence

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Convergence.total_repeat`](R2DPartI/Convergence.lean#L33) | 33 | P Q |
| [`Convergence.nonvacuous`](R2DPartI/Convergence.lean#L49) | 49 | P Q |
| [`Convergence.resolution`](R2DPartI/Convergence.lean#L55) | 55 | P Q C |
| [`Convergence.uniform_of_bounded`](R2DPartI/Convergence.lean#L83) | 83 | P Q C |
| [`Convergence.balanced_of_uniform`](R2DPartI/Convergence.lean#L99) | 99 | P Q C |
| [`Convergence.uniform_iff_balanced`](R2DPartI/Convergence.lean#L144) | 144 | P Q C |

## FiniteCuts

| Declaration | Line | Dependencies |
|---|---:|---|
| [`FiniteCuts.gap_bound`](R2DPartI/FiniteCuts.lean#L71) | 71 | P Q C |
| [`FiniteCuts.uniform_iff_returns`](R2DPartI/FiniteCuts.lean#L80) | 80 | P Q C |
| [`FiniteCuts.finite_iff`](R2DPartI/FiniteCuts.lean#L88) | 88 | P Q C |

## Occupied

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Occupied.count`](R2DPartI/Occupied.lean#L42) | 42 | P Q C |
| [`Occupied.kept_le`](R2DPartI/Occupied.lean#L47) | 47 | P Q C |
| [`Occupied.gamma_pos`](R2DPartI/Occupied.lean#L65) | 65 | P Q C |
| [`Occupied.q_pos`](R2DPartI/Occupied.lean#L69) | 69 | P Q C |
| [`Occupied.K_pos`](R2DPartI/Occupied.lean#L72) | 72 | P Q C |
| [`Occupied.decomposition`](R2DPartI/Occupied.lean#L76) | 76 | P Q C |
| [`Occupied.residual`](R2DPartI/Occupied.lean#L105) | 105 | P Q C |
| [`Occupied.p2_iff`](R2DPartI/Occupied.lean#L119) | 119 | P Q C |
| [`Occupied.gamma_one_iff`](R2DPartI/Occupied.lean#L132) | 132 | P Q C |
| [`Occupied.balanced_extensions`](R2DPartI/Occupied.lean#L142) | 142 | P Q |
| [`Occupied.balanced_repetitions`](R2DPartI/Occupied.lean#L147) | 147 | P Q |
| [`Occupied.p2_of_balance`](R2DPartI/Occupied.lean#L153) | 153 | P Q C |
| [`Occupied.ratio`](R2DPartI/Occupied.lean#L161) | 161 | P Q C |
| [`Occupied.all_positive_iff`](R2DPartI/Occupied.lean#L181) | 181 | P Q C |
| [`Occupied.counter_counts`](R2DPartI/Occupied.lean#L212) | 212 | P Q |
| [`Occupied.p1_without_p2`](R2DPartI/Occupied.lean#L217) | 217 | P Q C |
| [`Occupied.count_coordinates`](R2DPartI/Occupied.lean#L236) | 236 | P Q C |
| [`Occupied.log_retained_fraction`](R2DPartI/Occupied.lean#L244) | 244 | P Q C |
| [`Occupied.coordinate_calibration`](R2DPartI/Occupied.lean#L261) | 261 | P Q C |
| [`Occupied.p2_coordinates`](R2DPartI/Occupied.lean#L271) | 271 | P Q C |

## RealizedSymmetry

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RealizedSymmetry.constant_fibers`](R2DPartI/RealizedSymmetry.lean#L29) | 29 | P Q C |
| [`RealizedSymmetry.resolved`](R2DPartI/RealizedSymmetry.lean#L37) | 37 | P Q C |
| [`RealizedSymmetry.joint_p1_p2`](R2DPartI/RealizedSymmetry.lean#L57) | 57 | P Q C |

## ExtensionTests

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ExtensionTests.base`](R2DPartI/ExtensionTests.lean#L42) | 42 | P Q |
| [`ExtensionTests.added`](R2DPartI/ExtensionTests.lean#L46) | 46 | P Q C |
| [`ExtensionTests.response`](R2DPartI/ExtensionTests.lean#L49) | 49 | P Q C |
| [`ExtensionTests.one_side`](R2DPartI/ExtensionTests.lean#L58) | 58 | P Q C |
| [`ExtensionTests.checks_iff`](R2DPartI/ExtensionTests.lean#L76) | 76 | P Q C |
| [`ExtensionTests.universal_iff`](R2DPartI/ExtensionTests.lean#L96) | 96 | P Q C |
| [`ExtensionTests.count_tests`](R2DPartI/ExtensionTests.lean#L110) | 110 | P Q C |
| [`ExtensionTests.occupancy_iff`](R2DPartI/ExtensionTests.lean#L123) | 123 | P Q C |

## RankTest

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RankTest.insufficient_tests`](R2DPartI/RankTest.lean#L83) | 83 | P Q C |

## Minimum

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ExtensionTests.sum_zero`](R2DPartI/Minimum.lean#L25) | 25 | P Q C |
| [`ExtensionTests.row_iff`](R2DPartI/Minimum.lean#L30) | 30 | P Q C |
| [`ExtensionTests.too_few`](R2DPartI/Minimum.lean#L47) | 47 | P Q C |
| [`ExtensionTests.optimal`](R2DPartI/Minimum.lean#L65) | 65 | P Q C |

## BinaryLegs

| Declaration | Line | Dependencies |
|---|---:|---|
| [`BinaryLegs.cell_count`](R2DPartI/BinaryLegs.lean#L28) | 28 | P Q C |
| [`BinaryLegs.more_tails`](R2DPartI/BinaryLegs.lean#L37) | 37 | P Q C |
| [`BinaryLegs.fewer_tails`](R2DPartI/BinaryLegs.lean#L46) | 46 | P Q C |
| [`BinaryLegs.same_edge`](R2DPartI/BinaryLegs.lean#L56) | 56 | P Q C |
| [`BinaryLegs.same_edge_fails`](R2DPartI/BinaryLegs.lean#L64) | 64 | P Q C |
| [`BinaryLegs.central_pos`](R2DPartI/BinaryLegs.lean#L76) | 76 | P Q C |
| [`BinaryLegs.opposed_pos`](R2DPartI/BinaryLegs.lean#L81) | 81 | P Q C |
| [`BinaryLegs.pair_ratio`](R2DPartI/BinaryLegs.lean#L88) | 88 | P Q C |
| [`BinaryLegs.enclosing_counts`](R2DPartI/BinaryLegs.lean#L97) | 97 | P Q C |
| [`BinaryLegs.enclosing_ratio`](R2DPartI/BinaryLegs.lean#L105) | 105 | P Q C |
| [`BinaryLegs.total_iff`](R2DPartI/BinaryLegs.lean#L114) | 114 | P Q C |
| [`BinaryLegs.error_equivalence`](R2DPartI/BinaryLegs.lean#L150) | 150 | P Q C |
| [`BinaryLegs.from_enclosing_P1`](R2DPartI/BinaryLegs.lean#L159) | 159 | P Q C |
| [`BinaryLegs.from_pairs`](R2DPartI/BinaryLegs.lean#L174) | 174 | P Q C |
| [`BinaryLegs.matched_fails`](R2DPartI/BinaryLegs.lean#L185) | 185 | P Q C |
| [`BinaryLegs.five_each`](R2DPartI/BinaryLegs.lean#L193) | 193 | P Q C |

## RecurrenceMeasure

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RecurrenceMeasure.cancel`](R2DPartI/RecurrenceMeasure.lean#L35) | 35 | P Q C |
| [`RecurrenceMeasure.two_partitions`](R2DPartI/RecurrenceMeasure.lean#L45) | 45 | P Q C |
| [`RecurrenceMeasure.from_common_comparison`](R2DPartI/RecurrenceMeasure.lean#L58) | 58 | P Q C |
| [`RecurrenceMeasure.finite_exchange`](R2DPartI/RecurrenceMeasure.lean#L95) | 95 | P Q C |
| [`RecurrenceMeasure.from_finite_exchange`](R2DPartI/RecurrenceMeasure.lean#L115) | 115 | P Q C |
| [`RecurrenceMeasure.table_iff`](R2DPartI/RecurrenceMeasure.lean#L147) | 147 | P Q C |
| [`RecurrenceMeasure.Six.peer_totals`](R2DPartI/RecurrenceMeasure.lean#L188) | 188 | P Q C |
| [`RecurrenceMeasure.Six.enclosing_totals`](R2DPartI/RecurrenceMeasure.lean#L194) | 194 | P Q C |
| [`RecurrenceMeasure.Six.joined`](R2DPartI/RecurrenceMeasure.lean#L199) | 199 | P Q C |
| [`RecurrenceMeasure.Six.three_to_two`](R2DPartI/RecurrenceMeasure.lean#L209) | 209 | P Q C |
| [`RecurrenceMeasure.Six.doubled_fails`](R2DPartI/RecurrenceMeasure.lean#L220) | 220 | P Q C |

## RecurrenceTests

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RecurrenceTests.endpoint_difference`](R2DPartI/RecurrenceTests.lean#L28) | 28 | P Q C |
| [`RecurrenceTests.fixed_return`](R2DPartI/RecurrenceTests.lean#L46) | 46 | P Q C |
| [`RecurrenceTests.fixed_return_excludes_nonzero`](R2DPartI/RecurrenceTests.lean#L54) | 54 | P Q C |
| [`RecurrenceTests.log_counts_iff`](R2DPartI/RecurrenceTests.lean#L62) | 62 | P Q C |
| [`RecurrenceTests.log_two_three_impossible`](R2DPartI/RecurrenceTests.lean#L80) | 80 | P Q C |

## Background

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Background.residual`](R2DPartI/Background.lean#L26) | 26 | P Q C |
| [`Background.equal_load_iff`](R2DPartI/Background.lean#L35) | 35 | P Q C |
| [`Background.diagonal`](R2DPartI/Background.lean#L44) | 44 | P Q C |
| [`Background.common_classes`](R2DPartI/Background.lean#L60) | 60 | P Q C |
| [`Background.paired_laws`](R2DPartI/Background.lean#L76) | 76 | P Q C |
| [`Background.distinct_tests`](R2DPartI/Background.lean#L93) | 93 | P Q C |
| [`Background.integer_control`](R2DPartI/Background.lean#L102) | 102 | P Q C |
| [`Background.open_from_loss`](R2DPartI/Background.lean#L122) | 122 | P Q C |

## TerminalOrientation

| Declaration | Line | Dependencies |
|---|---:|---|
| [`TerminalOrientation.extrema`](R2DPartI/TerminalOrientation.lean#L24) | 24 | P Q C |
| [`TerminalOrientation.locally_finite_unbounded`](R2DPartI/TerminalOrientation.lean#L32) | 32 | P Q C |
| [`TerminalOrientation.endpoints`](R2DPartI/TerminalOrientation.lean#L56) | 56 | P Q C |
| [`TerminalOrientation.open_iff`](R2DPartI/TerminalOrientation.lean#L67) | 67 | P Q C |
| [`TerminalOrientation.recover_finish`](R2DPartI/TerminalOrientation.lean#L74) | 74 | P Q C |
| [`TerminalOrientation.recover_start`](R2DPartI/TerminalOrientation.lean#L83) | 83 | P Q C |
| [`TerminalOrientation.orientation_iff`](R2DPartI/TerminalOrientation.lean#L94) | 94 | P Q C |
| [`TerminalOrientation.back_ends`](R2DPartI/TerminalOrientation.lean#L124) | 124 | P |
| [`TerminalOrientation.back_open`](R2DPartI/TerminalOrientation.lean#L128) | 128 | P |
| [`TerminalOrientation.back_imbalance`](R2DPartI/TerminalOrientation.lean#L132) | 132 | P Q C |
| [`TerminalOrientation.same_visits`](R2DPartI/TerminalOrientation.lean#L140) | 140 | P Q C |
| [`TerminalOrientation.same_undirected`](R2DPartI/TerminalOrientation.lean#L149) | 149 | P Q C |
| [`TerminalOrientation.neutral_insufficient`](R2DPartI/TerminalOrientation.lean#L162) | 162 | P Q C |
| [`TerminalOrientation.example_open`](R2DPartI/TerminalOrientation.lean#L175) | 175 | P |
| [`TerminalOrientation.opposite_records`](R2DPartI/TerminalOrientation.lean#L182) | 182 | P Q C |
| [`TerminalOrientation.open_of_progress`](R2DPartI/TerminalOrientation.lean#L198) | 198 | P Q C |
| [`TerminalOrientation.Aligned.trans`](R2DPartI/TerminalOrientation.lean#L222) | 222 | P Q C |
| [`TerminalOrientation.Aligned.sign`](R2DPartI/TerminalOrientation.lean#L228) | 228 | P Q C |
| [`TerminalOrientation.step_aligned`](R2DPartI/TerminalOrientation.lean#L240) | 240 | P Q C |
| [`TerminalOrientation.orientation_chain`](R2DPartI/TerminalOrientation.lean#L251) | 251 | P Q C |

## Hierarchy

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Hierarchy.finite_of_separation`](R2DPartI/Hierarchy.lean#L27) | 27 | P Q C |
| [`Hierarchy.attained`](R2DPartI/Hierarchy.lean#L40) | 40 | P Q C |
| [`Hierarchy.terminal`](R2DPartI/Hierarchy.lean#L50) | 50 | P Q C |

## WorkedCycle

| Declaration | Line | Dependencies |
|---|---:|---|
| [`WorkedCycle.counts`](R2DPartI/WorkedCycle.lean#L30) | 30 | P Q C |
| [`WorkedCycle.paired`](R2DPartI/WorkedCycle.lean#L40) | 40 | P Q C |
| [`WorkedCycle.occurrences`](R2DPartI/WorkedCycle.lean#L53) | 53 | P Q C |
| [`WorkedCycle.slots`](R2DPartI/WorkedCycle.lean#L57) | 57 | P Q C |
| [`WorkedCycle.both_contexts`](R2DPartI/WorkedCycle.lean#L84) | 84 | P Q C |
| [`WorkedCycle.retentions`](R2DPartI/WorkedCycle.lean#L90) | 90 | P Q C |
| [`WorkedCycle.closure`](R2DPartI/WorkedCycle.lean#L96) | 96 | P Q C |
| [`WorkedCycle.recurrence`](R2DPartI/WorkedCycle.lean#L112) | 112 | P Q C |
| [`WorkedCycle.coexistence`](R2DPartI/WorkedCycle.lean#L125) | 125 | P Q C |

## StableReading

| Declaration | Line | Dependencies |
|---|---:|---|
| [`StableReading.equiv`](R2DPartI/StableReading.lean#L41) | 41 | P Q |
| [`StableReading.refines_original`](R2DPartI/StableReading.lean#L49) | 49 | P Q |
| [`StableReading.required`](R2DPartI/StableReading.lean#L55) | 55 | P Q |
| [`StableReading.decreases`](R2DPartI/StableReading.lean#L66) | 66 | P Q C |
| [`StableReading.stops`](R2DPartI/StableReading.lean#L71) | 71 | P Q C |
| [`StableReading.stable_at`](R2DPartI/StableReading.lean#L108) | 108 | P Q |
| [`StableReading.permanent`](R2DPartI/StableReading.lean#L115) | 115 | P Q |
| [`StableReading.stable_final`](R2DPartI/StableReading.lean#L125) | 125 | P Q C |
| [`StableReading.coarsest`](R2DPartI/StableReading.lean#L134) | 134 | P Q |
| [`StableReading.unique`](R2DPartI/StableReading.lean#L138) | 138 | P Q C |
| [`StableReading.label_iff`](R2DPartI/StableReading.lean#L147) | 147 | P Q C |
| [`StableReading.mandatory`](R2DPartI/StableReading.lean#L160) | 160 | P Q C |
| [`StableReading.all_depths`](R2DPartI/StableReading.lean#L171) | 171 | P Q C |

## ContinuationCounts

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ContinuationCounts.through_label`](R2DPartI/ContinuationCounts.lean#L25) | 25 | P Q C |
| [`ContinuationCounts.all_lengths`](R2DPartI/ContinuationCounts.lean#L45) | 45 | P Q C |
| [`ContinuationCounts.positive_only`](R2DPartI/ContinuationCounts.lean#L56) | 56 | P Q C |
| [`ContinuationCounts.complete_iff`](R2DPartI/ContinuationCounts.lean#L74) | 74 | P Q C |

## Alternating

| Declaration | Line | Dependencies |
|---|---:|---|
| [`Alternating.native_counts`](R2DPartI/Alternating.lean#L57) | 57 | P Q C |
| [`Alternating.count_once`](R2DPartI/Alternating.lean#L75) | 75 | P Q |
| [`Alternating.closed_equal`](R2DPartI/Alternating.lean#L85) | 85 | P Q C |
| [`Alternating.family_equal`](R2DPartI/Alternating.lean#L96) | 96 | P Q C |
| [`Alternating.log_error`](R2DPartI/Alternating.lean#L104) | 104 | P Q C |
| [`Alternating.tour_closed`](R2DPartI/Alternating.lean#L119) | 119 | P |
| [`Alternating.exhaustive`](R2DPartI/Alternating.lean#L124) | 124 | P |
| [`Alternating.tour_counts`](R2DPartI/Alternating.lean#L129) | 129 | P |
| [`Alternating.replication`](R2DPartI/Alternating.lean#L133) | 133 | P Q |
| [`Alternating.arbitrarily_large`](R2DPartI/Alternating.lean#L149) | 149 | P Q C |
| [`Alternating.not_uniform`](R2DPartI/Alternating.lean#L164) | 164 | P Q C |

## OneComparison

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OneComparison.branching`](R2DPartI/OneComparison.lean#L32) | 32 | P Q C |
| [`OneComparison.stable_source`](R2DPartI/OneComparison.lean#L39) | 39 | P Q C |
| [`OneComparison.forced`](R2DPartI/OneComparison.lean#L47) | 47 | P Q C |
| [`OneComparison.pooled_count`](R2DPartI/OneComparison.lean#L58) | 58 | P Q C |
| [`OneComparison.undistinguished`](R2DPartI/OneComparison.lean#L66) | 66 | P Q C |
| [`OneComparison.classifies`](R2DPartI/OneComparison.lean#L81) | 81 | — |
| [`OneComparison.counts`](R2DPartI/OneComparison.lean#L95) | 95 | P Q |
| [`OneComparison.size`](R2DPartI/OneComparison.lean#L106) | 106 | P Q |
| [`OneComparison.same_total`](R2DPartI/OneComparison.lean#L118) | 118 | P Q C |
| [`OneComparison.opposed_errors`](R2DPartI/OneComparison.lean#L134) | 134 | P Q C |
| [`OneComparison.not_determined`](R2DPartI/OneComparison.lean#L147) | 147 | P Q C |

## CountRules

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CountRules.once_rule`](R2DPartI/CountRules.lean#L28) | 28 | P Q C |
| [`CountRules.every_rule`](R2DPartI/CountRules.lean#L36) | 36 | — |
| [`CountRules.Rule.positive`](R2DPartI/CountRules.lean#L39) | 39 | — |
| [`CountRules.Rule.power`](R2DPartI/CountRules.lean#L45) | 45 | P |
| [`CountRules.binary_once`](R2DPartI/CountRules.lean#L51) | 51 | P Q |
| [`CountRules.binary_every`](R2DPartI/CountRules.lean#L98) | 98 | P Q C |
| [`CountRules.classification`](R2DPartI/CountRules.lean#L110) | 110 | P Q C |
| [`CountRules.split_iff`](R2DPartI/CountRules.lean#L123) | 123 | P Q C |
| [`CountRules.square`](R2DPartI/CountRules.lean#L133) | 133 | P |
| [`CountRules.cap`](R2DPartI/CountRules.lean#L139) | 139 | P |

## RuleConsequences

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RuleConsequences.support`](R2DPartI/RuleConsequences.lean#L35) | 35 | P Q C |
| [`RuleConsequences.all_live`](R2DPartI/RuleConsequences.lean#L39) | 39 | P Q C |
| [`RuleConsequences.extensions`](R2DPartI/RuleConsequences.lean#L43) | 43 | P Q |
| [`RuleConsequences.first`](R2DPartI/RuleConsequences.lean#L47) | 47 | P Q C |
| [`RuleConsequences.second`](R2DPartI/RuleConsequences.lean#L53) | 53 | P Q C |
| [`RuleConsequences.split_response`](R2DPartI/RuleConsequences.lean#L72) | 72 | P Q C |
| [`RuleConsequences.identification`](R2DPartI/RuleConsequences.lean#L90) | 90 | P Q C |
| [`RuleConsequences.coordinate_response`](R2DPartI/RuleConsequences.lean#L106) | 106 | P Q C |

## JointReading

| Declaration | Line | Dependencies |
|---|---:|---|
| [`JointReading.transfer`](R2DPartI/JointReading.lean#L33) | 33 | P Q C |
| [`JointReading.blind_joint`](R2DPartI/JointReading.lean#L43) | 43 | Q |
| [`JointReading.faithful_joint`](R2DPartI/JointReading.lean#L48) | 48 | P Q |
| [`JointReading.calibrated`](R2DPartI/JointReading.lean#L57) | 57 | P Q C |
| [`JointReading.blind_count`](R2DPartI/JointReading.lean#L71) | 71 | P Q C |
| [`JointReading.response`](R2DPartI/JointReading.lean#L80) | 80 | P Q C |
| [`JointReading.separate_insufficient`](R2DPartI/JointReading.lean#L89) | 89 | P Q C |
| [`JointReading.opposite`](R2DPartI/JointReading.lean#L103) | 103 | P Q |

## TwoReadings

| Declaration | Line | Dependencies |
|---|---:|---|
| [`TwoReadings.counts`](R2DPartI/TwoReadings.lean#L35) | 35 | P Q C |
| [`TwoReadings.both_laws`](R2DPartI/TwoReadings.lean#L49) | 49 | P Q C |

## SlotChoice

| Declaration | Line | Dependencies |
|---|---:|---|
| [`SlotChoice.all_onto`](R2DPartI/SlotChoice.lean#L39) | 39 | P Q C |
| [`SlotChoice.forced`](R2DPartI/SlotChoice.lean#L43) | 43 | P Q C |
| [`SlotChoice.erase_onto`](R2DPartI/SlotChoice.lean#L62) | 62 | P Q C |
| [`SlotChoice.all_count`](R2DPartI/SlotChoice.lean#L81) | 81 | P Q C |
| [`SlotChoice.one_fewer_iff`](R2DPartI/SlotChoice.lean#L86) | 86 | P Q C |
| [`SlotChoice.unique_iff`](R2DPartI/SlotChoice.lean#L104) | 104 | P Q C |
| [`SlotChoice.positive_slots`](R2DPartI/SlotChoice.lean#L115) | 115 | P Q C |
| [`SlotChoice.p2_iff_equal_fraction`](R2DPartI/SlotChoice.lean#L133) | 133 | P Q C |
| [`SlotChoice.universal_p2_iff`](R2DPartI/SlotChoice.lean#L151) | 151 | P Q C |
| [`SlotChoice.fixed_data`](R2DPartI/SlotChoice.lean#L195) | 195 | P Q C |
| [`SlotChoice.same_projections`](R2DPartI/SlotChoice.lean#L208) | 208 | P Q C |
| [`SlotChoice.different_p2`](R2DPartI/SlotChoice.lean#L225) | 225 | P Q C |

## PairedChoice

| Declaration | Line | Dependencies |
|---|---:|---|
| [`PairedChoice.involution`](R2DPartI/PairedChoice.lean#L33) | 33 | P Q |
| [`PairedChoice.total`](R2DPartI/PairedChoice.lean#L35) | 35 | P Q |
| [`PairedChoice.fiber_count`](R2DPartI/PairedChoice.lean#L56) | 56 | P Q C |
| [`PairedChoice.disjoint`](R2DPartI/PairedChoice.lean#L69) | 69 | P Q C |
| [`PairedChoice.cover`](R2DPartI/PairedChoice.lean#L73) | 73 | P Q C |
| [`PairedChoice.exhaust`](R2DPartI/PairedChoice.lean#L81) | 81 | P Q C |
| [`PairedChoice.exchange_plus`](R2DPartI/PairedChoice.lean#L91) | 91 | P Q C |
| [`PairedChoice.exchange_minus`](R2DPartI/PairedChoice.lean#L97) | 97 | P Q C |
| [`PairedChoice.apart`](R2DPartI/PairedChoice.lean#L101) | 101 | P Q C |
| [`PairedChoice.counts`](R2DPartI/PairedChoice.lean#L104) | 104 | P Q C |
| [`PairedChoice.ratios`](R2DPartI/PairedChoice.lean#L121) | 121 | P Q C |
| [`PairedChoice.complete_events`](R2DPartI/PairedChoice.lean#L139) | 139 | P Q C |
| [`PairedChoice.pooled_invariant`](R2DPartI/PairedChoice.lean#L145) | 145 | P Q C |
| [`PairedChoice.no_invariant_selector`](R2DPartI/PairedChoice.lean#L151) | 151 | P Q C |
| [`PairedChoice.choices`](R2DPartI/PairedChoice.lean#L163) | 163 | P Q C |
| [`PairedChoice.ordered_not_invariant`](R2DPartI/PairedChoice.lean#L183) | 183 | P Q C |
| [`PairedChoice.classification`](R2DPartI/PairedChoice.lean#L194) | 194 | P Q C |
| [`PairedChoice.five`](R2DPartI/PairedChoice.lean#L213) | 213 | P Q C |
| [`PairedChoice.one`](R2DPartI/PairedChoice.lean#L223) | 223 | P Q C |
| [`PairedChoice.regroup`](R2DPartI/PairedChoice.lean#L239) | 239 | P Q C |
| [`PairedChoice.exact_p1`](R2DPartI/PairedChoice.lean#L261) | 261 | P Q C |

## ComparisonGraph

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ComparisonGraph.fits_iff`](R2DPartI/ComparisonGraph.lean#L120) | 120 | P Q C |
| [`ComparisonGraph.connected_iff`](R2DPartI/ComparisonGraph.lean#L143) | 143 | P Q C |
| [`ComparisonGraph.connected_uniform_iff_p4`](R2DPartI/ComparisonGraph.lean#L157) | 157 | P Q C |
| [`ComparisonGraph.separated_example`](R2DPartI/ComparisonGraph.lean#L168) | 168 | P Q C |

## BackgroundChoice

| Declaration | Line | Dependencies |
|---|---:|---|
| [`BackgroundChoice.fits_iff`](R2DPartI/BackgroundChoice.lean#L46) | 46 | P Q C |
| [`BackgroundChoice.fits_iff_capacity`](R2DPartI/BackgroundChoice.lean#L76) | 76 | P Q C |
| [`BackgroundChoice.minimum_capacity`](R2DPartI/BackgroundChoice.lean#L81) | 81 | P Q C |
| [`BackgroundChoice.minimum_iff`](R2DPartI/BackgroundChoice.lean#L84) | 84 | P Q C |
| [`BackgroundChoice.uses_all`](R2DPartI/BackgroundChoice.lean#L91) | 91 | P Q C |
| [`BackgroundChoice.capacity_pos`](R2DPartI/BackgroundChoice.lean#L104) | 104 | P Q C |
| [`BackgroundChoice.law_iff`](R2DPartI/BackgroundChoice.lean#L117) | 117 | P Q C |
| [`BackgroundChoice.packing_of_regular`](R2DPartI/BackgroundChoice.lean#L125) | 125 | P Q C |
| [`BackgroundChoice.law_of_regular`](R2DPartI/BackgroundChoice.lean#L137) | 137 | P Q C |
| [`BackgroundChoice.Eight.no_empty_classes`](R2DPartI/BackgroundChoice.lean#L152) | 152 | P Q C |
| [`BackgroundChoice.Eight.counts`](R2DPartI/BackgroundChoice.lean#L163) | 163 | P Q C |
| [`BackgroundChoice.Eight.minima`](R2DPartI/BackgroundChoice.lean#L169) | 169 | P Q C |
| [`BackgroundChoice.Eight.unequal_packing`](R2DPartI/BackgroundChoice.lean#L182) | 182 | P Q C |
| [`BackgroundChoice.Eight.minimum_does_not_force_P5`](R2DPartI/BackgroundChoice.lean#L189) | 189 | P Q C |
| [`BackgroundChoice.coarsest_iff`](R2DPartI/BackgroundChoice.lean#L238) | 238 | P Q C |
| [`BackgroundChoice.coarsest_minimum`](R2DPartI/BackgroundChoice.lean#L259) | 259 | P Q C |
| [`BackgroundChoice.coarsest_regular`](R2DPartI/BackgroundChoice.lean#L276) | 276 | P Q C |
| [`BackgroundChoice.law_of_coarsest`](R2DPartI/BackgroundChoice.lean#L291) | 291 | P Q C |

## OrientationTest

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OrientationTest.every_stage`](R2DPartI/OrientationTest.lean#L24) | 24 | P Q C |
| [`OrientationTest.unchanged`](R2DPartI/OrientationTest.lean#L35) | 35 | P Q C |
| [`OrientationTest.no_orientation`](R2DPartI/OrientationTest.lean#L39) | 39 | P Q C |
| [`OrientationTest.visible`](R2DPartI/OrientationTest.lean#L46) | 46 | P Q C |

## NetMarks

| Declaration | Line | Dependencies |
|---|---:|---|
| [`NetMarks.saturation`](R2DPartI/NetMarks.lean#L24) | 24 | P Q C |
| [`NetMarks.parity`](R2DPartI/NetMarks.lean#L44) | 44 | P Q |
| [`NetMarks.forced`](R2DPartI/NetMarks.lean#L64) | 64 | P Q C |
| [`NetMarks.class_count`](R2DPartI/NetMarks.lean#L77) | 77 | P Q |
| [`NetMarks.all_checks`](R2DPartI/NetMarks.lean#L112) | 112 | P |
| [`NetMarks.division_perm`](R2DPartI/NetMarks.lean#L114) | 114 | P Q C |
| [`NetMarks.division_once`](R2DPartI/NetMarks.lean#L119) | 119 | P Q C |
| [`NetMarks.aggregate`](R2DPartI/NetMarks.lean#L125) | 125 | P Q C |
| [`NetMarks.proportional`](R2DPartI/NetMarks.lean#L132) | 132 | P Q C |
| [`NetMarks.slack`](R2DPartI/NetMarks.lean#L141) | 141 | P Q |
| [`NetMarks.same_passage`](R2DPartI/NetMarks.lean#L159) | 159 | P Q |

## NetReduction

| Declaration | Line | Dependencies |
|---|---:|---|
| [`NetReduction.cancel_pair`](R2DPartI/NetReduction.lean#L23) | 23 | P Q C |
| [`NetReduction.reduced_iff`](R2DPartI/NetReduction.lean#L41) | 41 | P Q C |
| [`NetReduction.determined`](R2DPartI/NetReduction.lean#L59) | 59 | P Q C |
| [`NetReduction.proportional`](R2DPartI/NetReduction.lean#L70) | 70 | P Q C |
| [`NetReduction.two_wholes`](R2DPartI/NetReduction.lean#L84) | 84 | P Q C |

## CarriedIdentity

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CarriedIdentity.size`](R2DPartI/CarriedIdentity.lean#L27) | 27 | — |
| [`CarriedIdentity.appears`](R2DPartI/CarriedIdentity.lean#L29) | 29 | P Q C |
| [`CarriedIdentity.net_separates`](R2DPartI/CarriedIdentity.lean#L37) | 37 | P Q C |
| [`CarriedIdentity.five`](R2DPartI/CarriedIdentity.lean#L41) | 41 | P Q C |
| [`CarriedIdentity.minimum`](R2DPartI/CarriedIdentity.lean#L44) | 44 | P Q C |
| [`CarriedIdentity.net_image`](R2DPartI/CarriedIdentity.lean#L49) | 49 | P Q C |
| [`CarriedIdentity.certificate`](R2DPartI/CarriedIdentity.lean#L64) | 64 | P |
| [`CarriedIdentity.anchors`](R2DPartI/CarriedIdentity.lean#L66) | 66 | — |
| [`CarriedIdentity.adjacent`](R2DPartI/CarriedIdentity.lean#L71) | 71 | P Q |
| [`CarriedIdentity.anchor_injective`](R2DPartI/CarriedIdentity.lean#L77) | 77 | P Q |
| [`CarriedIdentity.belongs`](R2DPartI/CarriedIdentity.lean#L85) | 85 | P Q C |
| [`CarriedIdentity.all_used`](R2DPartI/CarriedIdentity.lean#L91) | 91 | P Q C |
| [`CarriedIdentity.forced`](R2DPartI/CarriedIdentity.lean#L102) | 102 | P Q C |
| [`CarriedIdentity.unique`](R2DPartI/CarriedIdentity.lean#L115) | 115 | P Q C |
| [`CarriedIdentity.same_instance`](R2DPartI/CarriedIdentity.lean#L125) | 125 | P Q C |
| [`CarriedIdentity.different_first`](R2DPartI/CarriedIdentity.lean#L131) | 131 | P Q |

## OtherPassage

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OtherPassage.admissible`](R2DPartI/OtherPassage.lean#L26) | 26 | P |
| [`OtherPassage.enumeration`](R2DPartI/OtherPassage.lean#L73) | 73 | P |
| [`OtherPassage.later_iff`](R2DPartI/OtherPassage.lean#L75) | 75 | P Q |
| [`OtherPassage.exhaustive`](R2DPartI/OtherPassage.lean#L86) | 86 | P Q |
| [`OtherPassage.sixteen`](R2DPartI/OtherPassage.lean#L100) | 100 | — |
| [`OtherPassage.profiles`](R2DPartI/OtherPassage.lean#L112) | 112 | P |
| [`OtherPassage.both_complete`](R2DPartI/OtherPassage.lean#L128) | 128 | P Q C |
| [`OtherPassage.minimum`](R2DPartI/OtherPassage.lean#L136) | 136 | P Q C |
| [`OtherPassage.different`](R2DPartI/OtherPassage.lean#L145) | 145 | P Q |
| [`OtherPassage.per_mark`](R2DPartI/OtherPassage.lean#L155) | 155 | P Q C |
| [`OtherPassage.boundary_matters`](R2DPartI/OtherPassage.lean#L171) | 171 | P Q C |

## SharedEnclosure

| Declaration | Line | Dependencies |
|---|---:|---|
| [`SharedEnclosure.anchors`](R2DPartI/SharedEnclosure.lean#L38) | 38 | P Q C |
| [`SharedEnclosure.lower_bound`](R2DPartI/SharedEnclosure.lean#L43) | 43 | P Q C |
| [`SharedEnclosure.forced`](R2DPartI/SharedEnclosure.lean#L50) | 50 | P Q C |
| [`SharedEnclosure.unique`](R2DPartI/SharedEnclosure.lean#L73) | 73 | P Q C |
| [`SharedEnclosure.native`](R2DPartI/SharedEnclosure.lean#L86) | 86 | P Q |
| [`SharedEnclosure.capacity`](R2DPartI/SharedEnclosure.lean#L99) | 99 | P |
| [`SharedEnclosure.shortest`](R2DPartI/SharedEnclosure.lean#L105) | 105 | P Q C |
| [`SharedEnclosure.count_once`](R2DPartI/SharedEnclosure.lean#L114) | 114 | P Q |
| [`SharedEnclosure.p1_iff`](R2DPartI/SharedEnclosure.lean#L128) | 128 | P Q C |
| [`SharedEnclosure.p1`](R2DPartI/SharedEnclosure.lean#L141) | 141 | P Q C |

## PartialPassages

| Declaration | Line | Dependencies |
|---|---:|---|
| [`PartialPassages.bounds`](R2DPartI/PartialPassages.lean#L23) | 23 | P Q C |
| [`PartialPassages.ratio`](R2DPartI/PartialPassages.lean#L52) | 52 | P Q C |
| [`PartialPassages.approximate`](R2DPartI/PartialPassages.lean#L71) | 71 | P Q C |
| [`PartialPassages.tolerance`](R2DPartI/PartialPassages.lean#L82) | 82 | P Q C |

## BlockOccupancy

| Declaration | Line | Dependencies |
|---|---:|---|
| [`BlockOccupancy.five_words`](R2DPartI/BlockOccupancy.lean#L26) | 26 | P Q |
| [`BlockOccupancy.occurrence`](R2DPartI/BlockOccupancy.lean#L31) | 31 | P Q C |
| [`BlockOccupancy.in_catalogue`](R2DPartI/BlockOccupancy.lean#L54) | 54 | P Q C |
| [`BlockOccupancy.sixteen_places`](R2DPartI/BlockOccupancy.lean#L57) | 57 | P Q |
| [`BlockOccupancy.positive`](R2DPartI/BlockOccupancy.lean#L63) | 63 | P Q C |
| [`BlockOccupancy.member`](R2DPartI/BlockOccupancy.lean#L76) | 76 | P Q C |
| [`BlockOccupancy.bridge`](R2DPartI/BlockOccupancy.lean#L84) | 84 | P Q |
| [`BlockOccupancy.cross`](R2DPartI/BlockOccupancy.lean#L105) | 105 | P Q C |
| [`BlockOccupancy.necessity`](R2DPartI/BlockOccupancy.lean#L124) | 124 | P Q C |
| [`BlockOccupancy.total`](R2DPartI/BlockOccupancy.lean#L133) | 133 | P Q C |
| [`BlockOccupancy.iff_stable`](R2DPartI/BlockOccupancy.lean#L145) | 145 | P Q C |
| [`BlockOccupancy.nonzero_bias`](R2DPartI/BlockOccupancy.lean#L156) | 156 | P Q C |
| [`BlockOccupancy.lengths`](R2DPartI/BlockOccupancy.lean#L167) | 167 | P |
| [`BlockOccupancy.length_fails`](R2DPartI/BlockOccupancy.lean#L174) | 174 | P Q C |

## WholeCounts

| Declaration | Line | Dependencies |
|---|---:|---|
| [`WholeCounts.positive`](R2DPartI/WholeCounts.lean#L49) | 49 | P |
| [`WholeCounts.cross`](R2DPartI/WholeCounts.lean#L69) | 69 | P |
| [`WholeCounts.row_iff`](R2DPartI/WholeCounts.lean#L78) | 78 | P Q C |
| [`WholeCounts.delta_eq`](R2DPartI/WholeCounts.lean#L89) | 89 | P Q C |
| [`WholeCounts.occurrence_iff`](R2DPartI/WholeCounts.lean#L107) | 107 | P Q C |
| [`WholeCounts.calibration`](R2DPartI/WholeCounts.lean#L122) | 122 | P Q C |
| [`WholeCounts.calibrated_iff`](R2DPartI/WholeCounts.lean#L139) | 139 | P Q C |
| [`WholeCounts.both_iff`](R2DPartI/WholeCounts.lean#L148) | 148 | P Q C |
| [`WholeCounts.delta_repeat`](R2DPartI/WholeCounts.lean#L162) | 162 | P Q C |
| [`WholeCounts.forced`](R2DPartI/WholeCounts.lean#L176) | 176 | P Q C |
| [`WholeCounts.uniform_iff`](R2DPartI/WholeCounts.lean#L209) | 209 | P Q C |

## OccurrenceCuts

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OccurrenceCuts.step`](R2DPartI/OccurrenceCuts.lean#L37) | 37 | P |
| [`OccurrenceCuts.full`](R2DPartI/OccurrenceCuts.lean#L45) | 45 | P |
| [`OccurrenceCuts.maximum`](R2DPartI/OccurrenceCuts.lean#L51) | 51 | P |
| [`OccurrenceCuts.bounds`](R2DPartI/OccurrenceCuts.lean#L58) | 58 | P Q C |
| [`OccurrenceCuts.attain`](R2DPartI/OccurrenceCuts.lean#L74) | 74 | P Q C |
| [`OccurrenceCuts.forced`](R2DPartI/OccurrenceCuts.lean#L114) | 114 | P |
| [`OccurrenceCuts.identified_iff`](R2DPartI/OccurrenceCuts.lean#L125) | 125 | P Q C |
| [`OccurrenceCuts.cuts_iff`](R2DPartI/OccurrenceCuts.lean#L147) | 147 | P Q C |
| [`OccurrenceCuts.fresh_on_return`](R2DPartI/OccurrenceCuts.lean#L171) | 171 | P Q C |
| [`OccurrenceCuts.separated_sources`](R2DPartI/OccurrenceCuts.lean#L194) | 194 | P |
| [`OccurrenceCuts.sources_count`](R2DPartI/OccurrenceCuts.lean#L205) | 205 | P Q C |
| [`OccurrenceCuts.tour_forced`](R2DPartI/OccurrenceCuts.lean#L220) | 220 | P Q C |
| [`OccurrenceCuts.repeated_error`](R2DPartI/OccurrenceCuts.lean#L231) | 231 | P Q C |
| [`OccurrenceCuts.occupied_bounds`](R2DPartI/OccurrenceCuts.lean#L247) | 247 | P |
| [`OccurrenceCuts.feasible_48`](R2DPartI/OccurrenceCuts.lean#L254) | 254 | P Q C |
| [`OccurrenceCuts.two_completions`](R2DPartI/OccurrenceCuts.lean#L271) | 271 | P |
| [`OccurrenceCuts.native_48`](R2DPartI/OccurrenceCuts.lean#L281) | 281 | P Q C |
| [`OccurrenceCuts.same_totals_distinct_cuts`](R2DPartI/OccurrenceCuts.lean#L289) | 289 | P |

## AcrossPassages

| Declaration | Line | Dependencies |
|---|---:|---|
| [`AcrossPassages.constant`](R2DPartI/AcrossPassages.lean#L27) | 27 | P Q C |
| [`AcrossPassages.mass_pos`](R2DPartI/AcrossPassages.lean#L60) | 60 | P Q |
| [`AcrossPassages.fits_iff`](R2DPartI/AcrossPassages.lean#L69) | 69 | P Q C |
| [`AcrossPassages.mass_constant`](R2DPartI/AcrossPassages.lean#L87) | 87 | P Q |
| [`AcrossPassages.iff_consistent`](R2DPartI/AcrossPassages.lean#L102) | 102 | P Q C |

## StructuralExample

| Declaration | Line | Dependencies |
|---|---:|---|
| [`StructuralExample.native`](R2DPartI/StructuralExample.lean#L41) | 41 | P Q C |
| [`StructuralExample.fixed_instances`](R2DPartI/StructuralExample.lean#L45) | 45 | P Q C |
| [`StructuralExample.occurrences`](R2DPartI/StructuralExample.lean#L49) | 49 | P Q C |
| [`StructuralExample.exact_p1`](R2DPartI/StructuralExample.lean#L56) | 56 | P Q C |
| [`StructuralExample.occupied`](R2DPartI/StructuralExample.lean#L62) | 62 | P Q C |
| [`StructuralExample.allowed_iff`](R2DPartI/StructuralExample.lean#L71) | 71 | P Q C |
| [`StructuralExample.unique_mode`](R2DPartI/StructuralExample.lean#L78) | 78 | P Q C |
| [`StructuralExample.profiles`](R2DPartI/StructuralExample.lean#L88) | 88 | P Q C |
| [`StructuralExample.observed`](R2DPartI/StructuralExample.lean#L100) | 100 | P Q C |
| [`StructuralExample.permitted`](R2DPartI/StructuralExample.lean#L106) | 106 | P Q C |
| [`StructuralExample.same_carry`](R2DPartI/StructuralExample.lean#L115) | 115 | P Q C |
| [`StructuralExample.counts_leave_sites_open`](R2DPartI/StructuralExample.lean#L126) | 126 | P Q C |
| [`StructuralExample.different_ratios`](R2DPartI/StructuralExample.lean#L145) | 145 | P Q C |
| [`StructuralExample.no_common_bias`](R2DPartI/StructuralExample.lean#L153) | 153 | P Q C |
| [`StructuralExample.membership`](R2DPartI/StructuralExample.lean#L164) | 164 | P Q C |
| [`StructuralExample.possible_counts`](R2DPartI/StructuralExample.lean#L172) | 172 | P Q C |
| [`StructuralExample.between`](R2DPartI/StructuralExample.lean#L178) | 178 | P Q C |
| [`StructuralExample.single_structure`](R2DPartI/StructuralExample.lean#L189) | 189 | P Q C |

## FivePlaces

| Declaration | Line | Dependencies |
|---|---:|---|
| [`FivePlaces.finite_table`](R2DPartI/FivePlaces.lean#L34) | 34 | P Q C |
| [`FivePlaces.inside`](R2DPartI/FivePlaces.lean#L40) | 40 | P Q C |
| [`FivePlaces.one_degree`](R2DPartI/FivePlaces.lean#L43) | 43 | P Q C |
| [`FivePlaces.whole_degree`](R2DPartI/FivePlaces.lean#L48) | 48 | P Q C |
| [`FivePlaces.sample_counts`](R2DPartI/FivePlaces.lean#L51) | 51 | P Q C |
| [`FivePlaces.degree_iff`](R2DPartI/FivePlaces.lean#L62) | 62 | P Q C |
| [`FivePlaces.one_response`](R2DPartI/FivePlaces.lean#L88) | 88 | P Q C |
| [`FivePlaces.one_stable`](R2DPartI/FivePlaces.lean#L104) | 104 | P Q C |
| [`FivePlaces.one_depth`](R2DPartI/FivePlaces.lean#L120) | 120 | P Q C |
| [`FivePlaces.one_final`](R2DPartI/FivePlaces.lean#L126) | 126 | P Q C |
| [`FivePlaces.whole_response`](R2DPartI/FivePlaces.lean#L131) | 131 | P Q C |
| [`FivePlaces.whole_stable`](R2DPartI/FivePlaces.lean#L142) | 142 | P Q C |
| [`FivePlaces.whole_depth`](R2DPartI/FivePlaces.lean#L153) | 153 | P Q C |
| [`FivePlaces.whole_final`](R2DPartI/FivePlaces.lean#L157) | 157 | P Q C |
| [`FivePlaces.recovery`](R2DPartI/FivePlaces.lean#L162) | 162 | P Q C |

## MajorityDepth

| Declaration | Line | Dependencies |
|---|---:|---|
| [`MajorityDepth.lower_pos`](R2DPartI/MajorityDepth.lean#L43) | 43 | — |
| [`MajorityDepth.larger`](R2DPartI/MajorityDepth.lean#L48) | 48 | P Q |
| [`MajorityDepth.interior`](R2DPartI/MajorityDepth.lean#L65) | 65 | P Q C |
| [`MajorityDepth.first_lower`](R2DPartI/MajorityDepth.lean#L73) | 73 | P Q C |
| [`MajorityDepth.first_upper`](R2DPartI/MajorityDepth.lean#L85) | 85 | P Q C |
| [`MajorityDepth.separates`](R2DPartI/MajorityDepth.lean#L101) | 101 | P Q C |
| [`MajorityDepth.identifies`](R2DPartI/MajorityDepth.lean#L126) | 126 | P Q C |
| [`MajorityDepth.sharp`](R2DPartI/MajorityDepth.lean#L137) | 137 | P Q C |
| [`MajorityDepth.five`](R2DPartI/MajorityDepth.lean#L144) | 144 | — |
| [`MajorityDepth.nine`](R2DPartI/MajorityDepth.lean#L146) | 146 | — |

## CountedChanges

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CountedChanges.changed`](R2DPartI/CountedChanges.lean#L25) | 25 | P Q C |
| [`CountedChanges.recurrence`](R2DPartI/CountedChanges.lean#L59) | 59 | P Q C |
| [`CountedChanges.iff_equal`](R2DPartI/CountedChanges.lean#L75) | 75 | P Q C |
| [`CountedChanges.realize`](R2DPartI/CountedChanges.lean#L85) | 85 | P Q C |
| [`CountedChanges.insufficient`](R2DPartI/CountedChanges.lean#L101) | 101 | P Q C |

## SimultaneousChoices

| Declaration | Line | Dependencies |
|---|---:|---|
| [`SimultaneousChoices.none`](R2DPartI/SimultaneousChoices.lean#L27) | 27 | — |
| [`SimultaneousChoices.zero_above`](R2DPartI/SimultaneousChoices.lean#L29) | 29 | P Q |
| [`SimultaneousChoices.all_places`](R2DPartI/SimultaneousChoices.lean#L39) | 39 | P Q |
| [`SimultaneousChoices.single`](R2DPartI/SimultaneousChoices.lean#L45) | 45 | P |
| [`SimultaneousChoices.permuted`](R2DPartI/SimultaneousChoices.lean#L50) | 50 | P |
| [`SimultaneousChoices.expand`](R2DPartI/SimultaneousChoices.lean#L73) | 73 | P |
| [`SimultaneousChoices.root`](R2DPartI/SimultaneousChoices.lean#L83) | 83 | P Q C |
| [`SimultaneousChoices.cancel`](R2DPartI/SimultaneousChoices.lean#L92) | 92 | P |
| [`SimultaneousChoices.recover`](R2DPartI/SimultaneousChoices.lean#L105) | 105 | P Q C |
| [`SimultaneousChoices.complete`](R2DPartI/SimultaneousChoices.lean#L120) | 120 | P Q C |
| [`SimultaneousChoices.occupancy`](R2DPartI/SimultaneousChoices.lean#L130) | 130 | P Q C |
| [`SimultaneousChoices.collision`](R2DPartI/SimultaneousChoices.lean#L148) | 148 | P Q C |
| [`SimultaneousChoices.middle`](R2DPartI/SimultaneousChoices.lean#L160) | 160 | — |

## PositionWeights

| Declaration | Line | Dependencies |
|---|---:|---|
| [`PositionWeights.aligned`](R2DPartI/PositionWeights.lean#L36) | 36 | P Q C |
| [`PositionWeights.mark_at`](R2DPartI/PositionWeights.lean#L44) | 44 | P Q |
| [`PositionWeights.selected`](R2DPartI/PositionWeights.lean#L53) | 53 | P |
| [`PositionWeights.restrict`](R2DPartI/PositionWeights.lean#L67) | 67 | P |
| [`PositionWeights.conserved`](R2DPartI/PositionWeights.lean#L70) | 70 | P Q C |
| [`PositionWeights.singleton`](R2DPartI/PositionWeights.lean#L80) | 80 | P Q |
| [`PositionWeights.ten_singletons`](R2DPartI/PositionWeights.lean#L90) | 90 | P Q C |
| [`PositionWeights.double_total`](R2DPartI/PositionWeights.lean#L98) | 98 | P Q C |
| [`PositionWeights.nonnegative`](R2DPartI/PositionWeights.lean#L127) | 127 | P Q C |
| [`PositionWeights.five_witnesses`](R2DPartI/PositionWeights.lean#L158) | 158 | P |
| [`PositionWeights.letter_weights`](R2DPartI/PositionWeights.lean#L165) | 165 | P Q |
| [`PositionWeights.signed`](R2DPartI/PositionWeights.lean#L171) | 171 | P Q C |
| [`PositionWeights.all_divisions`](R2DPartI/PositionWeights.lean#L194) | 194 | P Q C |

## ExchangeTest

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ExchangeTest.swap_test`](R2DPartI/ExchangeTest.lean#L41) | 41 | P Q C |
| [`ExchangeTest.extend_pair`](R2DPartI/ExchangeTest.lean#L62) | 62 | P Q C |
| [`ExchangeTest.necessary`](R2DPartI/ExchangeTest.lean#L70) | 70 | P Q C |
| [`ExchangeTest.anchored`](R2DPartI/ExchangeTest.lean#L84) | 84 | P Q C |
| [`ExchangeTest.separate`](R2DPartI/ExchangeTest.lean#L97) | 97 | P Q C |
| [`ExchangeTest.sum_formula`](R2DPartI/ExchangeTest.lean#L104) | 104 | P Q C |
| [`ExchangeTest.sufficient`](R2DPartI/ExchangeTest.lean#L111) | 111 | P Q C |
| [`ExchangeTest.invariant_iff_rectangles`](R2DPartI/ExchangeTest.lean#L116) | 116 | P Q C |
| [`ExchangeTest.invariant_iff_separated`](R2DPartI/ExchangeTest.lean#L120) | 120 | P Q C |
| [`ExchangeTest.anchored_iff`](R2DPartI/ExchangeTest.lean#L124) | 124 | P Q C |
| [`ExchangeTest.column_fixed`](R2DPartI/ExchangeTest.lean#L144) | 144 | P Q C |
| [`ExchangeTest.rigidity`](R2DPartI/ExchangeTest.lean#L155) | 155 | P Q C |
| [`ExchangeTest.all_counts_iff`](R2DPartI/ExchangeTest.lean#L169) | 169 | P Q C |
| [`ExchangeTest.indicator_count`](R2DPartI/ExchangeTest.lean#L178) | 178 | P Q C |
| [`ExchangeTest.fiber_counts_iff`](R2DPartI/ExchangeTest.lean#L183) | 183 | P Q C |
| [`ExchangeTest.witness`](R2DPartI/ExchangeTest.lean#L192) | 192 | P Q C |
| [`ExchangeTest.indispensable`](R2DPartI/ExchangeTest.lean#L210) | 210 | P Q C |
| [`ExchangeTest.restricted_example`](R2DPartI/ExchangeTest.lean#L232) | 232 | P Q C |

## ProfileLaw

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ProfileLaw.transfer_iff`](R2DPartI/ProfileLaw.lean#L33) | 33 | P Q C |
| [`ProfileLaw.component_iff`](R2DPartI/ProfileLaw.lean#L49) | 49 | P Q C |
| [`ProfileLaw.anchor`](R2DPartI/ProfileLaw.lean#L62) | 62 | P Q C |
| [`ProfileLaw.scale_iff`](R2DPartI/ProfileLaw.lean#L71) | 71 | P Q C |
| [`ProfileLaw.fixed_total`](R2DPartI/ProfileLaw.lean#L87) | 87 | P Q C |
| [`ProfileLaw.fixed_counts`](R2DPartI/ProfileLaw.lean#L99) | 99 | P Q C |
| [`ProfileLaw.disconnected`](R2DPartI/ProfileLaw.lean#L119) | 119 | P Q C |

## EnclosingCover

| Declaration | Line | Dependencies |
|---|---:|---|
| [`EnclosingCover.double_count`](R2DPartI/EnclosingCover.lean#L41) | 41 | P Q C |
| [`EnclosingCover.regular_total`](R2DPartI/EnclosingCover.lean#L48) | 48 | P Q |
| [`EnclosingCover.regular_mean`](R2DPartI/EnclosingCover.lean#L54) | 54 | P Q C |
| [`EnclosingCover.positive`](R2DPartI/EnclosingCover.lean#L58) | 58 | P Q C |
| [`EnclosingCover.ratio_iff`](R2DPartI/EnclosingCover.lean#L66) | 66 | P Q C |
| [`EnclosingCover.ratio`](R2DPartI/EnclosingCover.lean#L79) | 79 | P Q C |
| [`EnclosingCover.calibrated`](R2DPartI/EnclosingCover.lean#L105) | 105 | P Q C |
| [`EnclosingCover.p2_iff`](R2DPartI/EnclosingCover.lean#L119) | 119 | P Q C |
| [`EnclosingCover.from_regular`](R2DPartI/EnclosingCover.lean#L132) | 132 | P Q C |
| [`EnclosingCover.mere_coverage`](R2DPartI/EnclosingCover.lean#L140) | 140 | P Q C |
| [`EnclosingCover.incidence_alone`](R2DPartI/EnclosingCover.lean#L154) | 154 | P Q C |
| [`EnclosingCover.unequal_degrees`](R2DPartI/EnclosingCover.lean#L165) | 165 | P Q C |

## PreservedExpression

| Declaration | Line | Dependencies |
|---|---:|---|
| [`PreservedExpression.identifiable`](R2DPartI/PreservedExpression.lean#L42) | 42 | P Q C |
| [`PreservedExpression.positive`](R2DPartI/PreservedExpression.lean#L53) | 53 | P Q C |
| [`PreservedExpression.from_law`](R2DPartI/PreservedExpression.lean#L67) | 67 | P Q C |
| [`PreservedExpression.derive`](R2DPartI/PreservedExpression.lean#L90) | 90 | P Q C |
| [`PreservedExpression.characterization`](R2DPartI/PreservedExpression.lean#L98) | 98 | P Q C |

## CoverExample

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CoverExample.exact_occurrence`](R2DPartI/CoverExample.lean#L44) | 44 | P Q C |
| [`CoverExample.factors`](R2DPartI/CoverExample.lean#L46) | 46 | P Q C |
| [`CoverExample.nonzero`](R2DPartI/CoverExample.lean#L49) | 49 | P Q C |
| [`CoverExample.fixed_domain`](R2DPartI/CoverExample.lean#L77) | 77 | P Q C |
| [`CoverExample.tests`](R2DPartI/CoverExample.lean#L95) | 95 | P Q C |
| [`CoverExample.both_preserve`](R2DPartI/CoverExample.lean#L99) | 99 | P Q C |
| [`CoverExample.counts`](R2DPartI/CoverExample.lean#L106) | 106 | P Q C |
| [`CoverExample.cover`](R2DPartI/CoverExample.lean#L112) | 112 | P Q C |
| [`CoverExample.stable_law`](R2DPartI/CoverExample.lean#L116) | 116 | P Q C |
| [`CoverExample.unequal`](R2DPartI/CoverExample.lean#L119) | 119 | P Q C |
| [`CoverExample.stable_failure`](R2DPartI/CoverExample.lean#L127) | 127 | P Q C |

## ResolvedRecords

| Declaration | Line | Dependencies |
|---|---:|---|
| [`ResolvedRecords.isolated`](R2DPartI/ResolvedRecords.lean#L19) | 19 | P Q C |
| [`ResolvedRecords.coord_iff`](R2DPartI/ResolvedRecords.lean#L54) | 54 | P Q C |
| [`ResolvedRecords.exact_tail`](R2DPartI/ResolvedRecords.lean#L65) | 65 | P Q C |
| [`ResolvedRecords.all_records`](R2DPartI/ResolvedRecords.lean#L81) | 81 | P Q C |
| [`ResolvedRecords.joint_iff`](R2DPartI/ResolvedRecords.lean#L92) | 92 | P Q C |
| [`ResolvedRecords.alternating`](R2DPartI/ResolvedRecords.lean#L128) | 128 | P Q C |

## MatchedExtensions

| Declaration | Line | Dependencies |
|---|---:|---|
| [`MatchedExtensions.along`](R2DPartI/MatchedExtensions.lean#L44) | 44 | — |
| [`MatchedExtensions.incidence_step`](R2DPartI/MatchedExtensions.lean#L53) | 53 | P Q C |
| [`MatchedExtensions.row_step`](R2DPartI/MatchedExtensions.lean#L62) | 62 | P Q C |
| [`MatchedExtensions.preserved`](R2DPartI/MatchedExtensions.lean#L70) | 70 | P Q C |
| [`MatchedExtensions.paired`](R2DPartI/MatchedExtensions.lean#L84) | 84 | P Q C |
| [`MatchedExtensions.common`](R2DPartI/MatchedExtensions.lean#L90) | 90 | P Q C |
| [`MatchedExtensions.connected_law`](R2DPartI/MatchedExtensions.lean#L104) | 104 | P Q C |
| [`MatchedExtensions.decompose`](R2DPartI/MatchedExtensions.lean#L133) | 133 | P Q C |
| [`MatchedExtensions.from_proportions`](R2DPartI/MatchedExtensions.lean#L139) | 139 | P Q C |
| [`MatchedExtensions.single_increment`](R2DPartI/MatchedExtensions.lean#L160) | 160 | P Q C |
| [`MatchedExtensions.universal_iff`](R2DPartI/MatchedExtensions.lean#L170) | 170 | P Q C |
| [`MatchedExtensions.component_law`](R2DPartI/MatchedExtensions.lean#L182) | 182 | P Q C |
| [`MatchedExtensions.exact_p1`](R2DPartI/MatchedExtensions.lean#L221) | 221 | P Q C |
| [`MatchedExtensions.bias_two`](R2DPartI/MatchedExtensions.lean#L225) | 225 | P Q C |
| [`MatchedExtensions.block_proportions`](R2DPartI/MatchedExtensions.lean#L241) | 241 | P Q C |
| [`MatchedExtensions.block_exchange`](R2DPartI/MatchedExtensions.lean#L251) | 251 | P Q C |
| [`MatchedExtensions.grouped_law`](R2DPartI/MatchedExtensions.lean#L266) | 266 | P Q C |
| [`MatchedExtensions.connected_unnecessary`](R2DPartI/MatchedExtensions.lean#L272) | 272 | P Q C |
| [`MatchedExtensions.within`](R2DPartI/MatchedExtensions.lean#L292) | 292 | P Q C |
| [`MatchedExtensions.all_rows`](R2DPartI/MatchedExtensions.lean#L301) | 301 | P Q C |
| [`MatchedExtensions.contrasts`](R2DPartI/MatchedExtensions.lean#L306) | 306 | P Q C |
| [`MatchedExtensions.separate_failure`](R2DPartI/MatchedExtensions.lean#L312) | 312 | P Q C |

## LegConsistency

| Declaration | Line | Dependencies |
|---|---:|---|
| [`LegConsistency.state_sum`](R2DPartI/LegConsistency.lean#L24) | 24 | P Q C |
| [`LegConsistency.fixed_occurrence_excludes_sum`](R2DPartI/LegConsistency.lean#L35) | 35 | P Q C |
| [`LegConsistency.return_bound`](R2DPartI/LegConsistency.lean#L44) | 44 | P Q C |
| [`LegConsistency.closure_sum`](R2DPartI/LegConsistency.lean#L52) | 52 | P Q C |
| [`LegConsistency.occupancy_bound`](R2DPartI/LegConsistency.lean#L60) | 60 | P Q C |
| [`LegConsistency.fixed_occupancy_bound`](R2DPartI/LegConsistency.lean#L70) | 70 | P Q C |
| [`LegConsistency.uniform_budget`](R2DPartI/LegConsistency.lean#L79) | 79 | P Q C |
| [`LegConsistency.exact_excludes_sum`](R2DPartI/LegConsistency.lean#L88) | 88 | P Q C |
| [`LegConsistency.fit_iff`](R2DPartI/LegConsistency.lean#L101) | 101 | P Q C |
| [`LegConsistency.two_background_readings`](R2DPartI/LegConsistency.lean#L139) | 139 | P Q C |
| [`LegConsistency.two_legs`](R2DPartI/LegConsistency.lean#L150) | 150 | P Q C |
| [`LegConsistency.fixed_loss_obstruction`](R2DPartI/LegConsistency.lean#L186) | 186 | P Q C |
| [`LegConsistency.varying_counts`](R2DPartI/LegConsistency.lean#L204) | 204 | P Q C |
| [`LegConsistency.increment_bounds`](R2DPartI/LegConsistency.lean#L255) | 255 | P Q C |
| [`LegConsistency.single_leg`](R2DPartI/LegConsistency.lean#L263) | 263 | P Q C |
| [`LegConsistency.opposed_contexts`](R2DPartI/LegConsistency.lean#L286) | 286 | P Q C |

## OpposedExchange

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OpposedExchange.inside`](R2DPartI/OpposedExchange.lean#L35) | 35 | P Q |
| [`OpposedExchange.outside`](R2DPartI/OpposedExchange.lean#L39) | 39 | P Q C |
| [`OpposedExchange.forward_count`](R2DPartI/OpposedExchange.lean#L43) | 43 | P Q C |
| [`OpposedExchange.backward_count`](R2DPartI/OpposedExchange.lean#L46) | 46 | P Q C |
| [`OpposedExchange.undo_send`](R2DPartI/OpposedExchange.lean#L65) | 65 | P Q C |
| [`OpposedExchange.send_undo`](R2DPartI/OpposedExchange.lean#L69) | 69 | P Q C |
| [`OpposedExchange.recovers`](R2DPartI/OpposedExchange.lean#L91) | 91 | P Q C |
| [`OpposedExchange.distinct`](R2DPartI/OpposedExchange.lean#L94) | 94 | P Q C |
| [`OpposedExchange.inward_ext`](R2DPartI/OpposedExchange.lean#L103) | 103 | P Q |
| [`OpposedExchange.covers_iff`](R2DPartI/OpposedExchange.lean#L111) | 111 | P Q C |
| [`OpposedExchange.total_out`](R2DPartI/OpposedExchange.lean#L125) | 125 | P Q C |
| [`OpposedExchange.total_in`](R2DPartI/OpposedExchange.lean#L131) | 131 | P Q C |
| [`OpposedExchange.p3_iff`](R2DPartI/OpposedExchange.lean#L139) | 139 | P Q C |
| [`OpposedExchange.sigma_count`](R2DPartI/OpposedExchange.lean#L155) | 155 | P Q C |
| [`OpposedExchange.high_count`](R2DPartI/OpposedExchange.lean#L166) | 166 | P Q C |
| [`OpposedExchange.fiber_bij`](R2DPartI/OpposedExchange.lean#L169) | 169 | P Q C |
| [`OpposedExchange.low_count`](R2DPartI/OpposedExchange.lean#L175) | 175 | P Q C |
| [`OpposedExchange.minimum_flat`](R2DPartI/OpposedExchange.lean#L182) | 182 | P Q C |
| [`OpposedExchange.minimum_before`](R2DPartI/OpposedExchange.lean#L189) | 189 | P Q C |
| [`OpposedExchange.minimum_after`](R2DPartI/OpposedExchange.lean#L194) | 194 | P Q C |
| [`OpposedExchange.p5_iff`](R2DPartI/OpposedExchange.lean#L202) | 202 | P Q C |
| [`OpposedExchange.joint_iff`](R2DPartI/OpposedExchange.lean#L231) | 231 | P Q C |
| [`OpposedExchange.incomplete`](R2DPartI/OpposedExchange.lean#L248) | 248 | P Q C |
| [`OpposedExchange.unrestricted`](R2DPartI/OpposedExchange.lean#L262) | 262 | P Q C |
| [`OpposedExchange.half_counts`](R2DPartI/OpposedExchange.lean#L286) | 286 | P Q C |
| [`OpposedExchange.partial_coverage`](R2DPartI/OpposedExchange.lean#L300) | 300 | P Q C |

## RecurrenceClosure

| Declaration | Line | Dependencies |
|---|---:|---|
| [`RecurrenceClosure.marked`](R2DPartI/RecurrenceClosure.lean#L45) | 45 | P Q C |
| [`RecurrenceClosure.reconstruct`](R2DPartI/RecurrenceClosure.lean#L57) | 57 | P Q C |
| [`RecurrenceClosure.zero_sum`](R2DPartI/RecurrenceClosure.lean#L68) | 68 | P Q C |
| [`RecurrenceClosure.totals`](R2DPartI/RecurrenceClosure.lean#L79) | 79 | P Q C |
| [`RecurrenceClosure.positive_iff`](R2DPartI/RecurrenceClosure.lean#L88) | 88 | P Q C |
| [`RecurrenceClosure.universal_iff`](R2DPartI/RecurrenceClosure.lean#L104) | 104 | P Q C |
| [`RecurrenceClosure.by_permutation`](R2DPartI/RecurrenceClosure.lean#L110) | 110 | P Q C |
| [`RecurrenceClosure.regroup`](R2DPartI/RecurrenceClosure.lean#L119) | 119 | P Q C |
| [`RecurrenceClosure.from_pairs`](R2DPartI/RecurrenceClosure.lean#L128) | 128 | P Q C |
| [`RecurrenceClosure.representative_iff`](R2DPartI/RecurrenceClosure.lean#L144) | 144 | P Q C |
| [`RecurrenceClosure.paired_by_counts`](R2DPartI/RecurrenceClosure.lean#L171) | 171 | P Q C |
| [`RecurrenceClosure.three_entries`](R2DPartI/RecurrenceClosure.lean#L209) | 209 | P Q C |
| [`RecurrenceClosure.no_permutation`](R2DPartI/RecurrenceClosure.lean#L234) | 234 | P Q C |
| [`RecurrenceClosure.balanced_six`](R2DPartI/RecurrenceClosure.lean#L252) | 252 | P Q C |
| [`RecurrenceClosure.six_entries`](R2DPartI/RecurrenceClosure.lean#L267) | 267 | P Q C |

## BackgroundRoutes

| Declaration | Line | Dependencies |
|---|---:|---|
| [`BackgroundRoutes.up_pos`](R2DPartI/BackgroundRoutes.lean#L26) | 26 | — |
| [`BackgroundRoutes.down_pos`](R2DPartI/BackgroundRoutes.lean#L27) | 27 | — |
| [`BackgroundRoutes.local_iff`](R2DPartI/BackgroundRoutes.lean#L29) | 29 | P Q C |
| [`BackgroundRoutes.laws_iff`](R2DPartI/BackgroundRoutes.lean#L57) | 57 | P Q C |
| [`BackgroundRoutes.positive`](R2DPartI/BackgroundRoutes.lean#L64) | 64 | P Q C |
| [`BackgroundRoutes.carried`](R2DPartI/BackgroundRoutes.lean#L70) | 70 | P Q |
| [`BackgroundRoutes.necessary`](R2DPartI/BackgroundRoutes.lean#L81) | 81 | P Q |
| [`BackgroundRoutes.common_scale`](R2DPartI/BackgroundRoutes.lean#L87) | 87 | P Q C |
| [`BackgroundRoutes.build`](R2DPartI/BackgroundRoutes.lean#L100) | 100 | P Q C |
| [`BackgroundRoutes.finite_test`](R2DPartI/BackgroundRoutes.lean#L122) | 122 | P Q C |
| [`BackgroundRoutes.existence_iff`](R2DPartI/BackgroundRoutes.lean#L129) | 129 | P Q C |
| [`BackgroundRoutes.same_total`](R2DPartI/BackgroundRoutes.lean#L141) | 141 | P Q C |
| [`BackgroundRoutes.agreement`](R2DPartI/BackgroundRoutes.lean#L167) | 167 | P Q C |
| [`BackgroundRoutes.conflict`](R2DPartI/BackgroundRoutes.lean#L174) | 174 | P Q C |
| [`BackgroundRoutes.different_sizes`](R2DPartI/BackgroundRoutes.lean#L184) | 184 | P Q |

## TerminalPath

| Declaration | Line | Dependencies |
|---|---:|---|
| [`TerminalPath.grows`](R2DPartI/TerminalPath.lean#L25) | 25 | P Q C |
| [`TerminalPath.increasing`](R2DPartI/TerminalPath.lean#L34) | 34 | P Q C |
| [`TerminalPath.state_iff`](R2DPartI/TerminalPath.lean#L40) | 40 | P Q C |
| [`TerminalPath.open_iff`](R2DPartI/TerminalPath.lean#L47) | 47 | P Q C |
| [`TerminalPath.return_obstruction`](R2DPartI/TerminalPath.lean#L60) | 60 | P Q C |
| [`TerminalPath.step_iff`](R2DPartI/TerminalPath.lean#L71) | 71 | P Q C |
| [`TerminalPath.hidden_return`](R2DPartI/TerminalPath.lean#L79) | 79 | P Q C |
| [`TerminalPath.chain_iff`](R2DPartI/TerminalPath.lean#L99) | 99 | P Q C |
| [`TerminalPath.accumulate`](R2DPartI/TerminalPath.lean#L107) | 107 | P Q |
| [`TerminalPath.endpoints_dvd`](R2DPartI/TerminalPath.lean#L119) | 119 | P Q |
| [`TerminalPath.exact_span`](R2DPartI/TerminalPath.lean#L129) | 129 | P Q C |
| [`TerminalPath.two_steps`](R2DPartI/TerminalPath.lean#L150) | 150 | P Q C |
| [`TerminalPath.unbounded_iff`](R2DPartI/TerminalPath.lean#L166) | 166 | P Q C |
| [`TerminalPath.alternating`](R2DPartI/TerminalPath.lean#L180) | 180 | P Q C |
| [`TerminalPath.segment`](R2DPartI/TerminalPath.lean#L217) | 217 | P Q C |
| [`TerminalPath.gap`](R2DPartI/TerminalPath.lean#L227) | 227 | P Q C |
| [`TerminalPath.levels`](R2DPartI/TerminalPath.lean#L240) | 240 | P Q C |
| [`TerminalPath.terminal`](R2DPartI/TerminalPath.lean#L266) | 266 | P Q C |

## OrientationSource

| Declaration | Line | Dependencies |
|---|---:|---|
| [`OrientationSource.involutive`](R2DPartI/OrientationSource.lean#L27) | 27 | — |
| [`OrientationSource.commute`](R2DPartI/OrientationSource.lean#L30) | 30 | — |
| [`OrientationSource.compose`](R2DPartI/OrientationSource.lean#L33) | 33 | — |
| [`OrientationSource.faithful`](R2DPartI/OrientationSource.lean#L36) | 36 | — |
| [`OrientationSource.along`](R2DPartI/OrientationSource.lean#L60) | 60 | — |
| [`OrientationSource.necessary`](R2DPartI/OrientationSource.lean#L66) | 66 | — |
| [`OrientationSource.agree`](R2DPartI/OrientationSource.lean#L70) | 70 | Q |
| [`OrientationSource.downward`](R2DPartI/OrientationSource.lean#L79) | 79 | Q C |
| [`OrientationSource.equations`](R2DPartI/OrientationSource.lean#L102) | 102 | — |
| [`OrientationSource.opposite`](R2DPartI/OrientationSource.lean#L112) | 112 | — |
| [`OrientationSource.free_outside`](R2DPartI/OrientationSource.lean#L122) | 122 | P Q C |
| [`OrientationSource.connected`](R2DPartI/OrientationSource.lean#L137) | 137 | P Q C |
| [`OrientationSource.unique_iff`](R2DPartI/OrientationSource.lean#L147) | 147 | P Q C |
| [`OrientationSource.reversed`](R2DPartI/OrientationSource.lean#L163) | 163 | P |
| [`OrientationSource.reversed_assignment`](R2DPartI/OrientationSource.lean#L171) | 171 | P |
| [`OrientationSource.reversal_forced`](R2DPartI/OrientationSource.lean#L178) | 178 | P Q |
| [`OrientationSource.unique_without_forward`](R2DPartI/OrientationSource.lean#L195) | 195 | P Q |

## JointRealization

| Declaration | Line | Dependencies |
|---|---:|---|
| [`JointRealization.ratio`](R2DPartI/JointRealization.lean#L29) | 29 | P Q C |
| [`JointRealization.product`](R2DPartI/JointRealization.lean#L33) | 33 | P Q C |
| [`JointRealization.axis`](R2DPartI/JointRealization.lean#L39) | 39 | P Q C |
| [`JointRealization.size`](R2DPartI/JointRealization.lean#L45) | 45 | P Q C |
| [`JointRealization.leg`](R2DPartI/JointRealization.lean#L58) | 58 | P Q C |
| [`JointRealization.contexts`](R2DPartI/JointRealization.lean#L78) | 78 | P Q C |
| [`JointRealization.recurrence`](R2DPartI/JointRealization.lean#L93) | 93 | P Q C |
| [`JointRealization.endpoints`](R2DPartI/JointRealization.lean#L115) | 115 | P Q C |
| [`JointRealization.simultaneous`](R2DPartI/JointRealization.lean#L136) | 136 | P Q C |
| [`JointRealization.mean_count`](R2DPartI/JointRealization.lean#L159) | 159 | P Q C |
| [`JointRealization.increment_injective`](R2DPartI/JointRealization.lean#L166) | 166 | P Q C |
| [`JointRealization.same_increment_iff`](R2DPartI/JointRealization.lean#L177) | 177 | P Q C |
| [`JointRealization.example_counts`](R2DPartI/JointRealization.lean#L184) | 184 | P Q C |

## CountControls

| Declaration | Line | Dependencies |
|---|---:|---|
| [`CountControls.coordinates`](R2DPartI/CountControls.lean#L75) | 75 | P Q C |
| [`CountControls.one_iff`](R2DPartI/CountControls.lean#L84) | 84 | P Q C |
| [`CountControls.two_iff`](R2DPartI/CountControls.lean#L97) | 97 | P Q C |
| [`CountControls.three_iff`](R2DPartI/CountControls.lean#L110) | 110 | P Q C |
| [`CountControls.four_iff`](R2DPartI/CountControls.lean#L113) | 113 | P Q C |
| [`CountControls.five_iff`](R2DPartI/CountControls.lean#L119) | 119 | P Q C |
| [`CountControls.open_iff`](R2DPartI/CountControls.lean#L134) | 134 | P |
| [`CountControls.independent`](R2DPartI/CountControls.lean#L140) | 140 | P Q C |
