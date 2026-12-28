# Addendum 225 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-225-what-counts-the-returns.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

A boundary can recognize a completed return after losing its tally. Exact counting requires every history with the same retained answer to contain the same number of returns. For an indefinitely repeatable unit, a stable record is exact or eventually periodic.

## Scope of verification

The project contains 133 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Recovery, counts along paths, complete return and the two-path obstruction | [Passage](Passage.lean) |
| Classification of stable readings and consequences of a repeated answer | [ReturnPeriod](ReturnPeriod.lean) |
| Relative calibration and obstruction to a nonzero additive tally | [Ratio](Ratio.lean) |
| Thresholds, continuation tests and separation of adjacent counts | [Enclosing](Enclosing.lean) |
| Resolution at two cuts and the initial range of distinct readings | [TwoCuts](TwoCuts.lean), [Compact](Compact.lean) |
| Persistent completion, minimum number of values and successive attainment | [Finish](Finish.lean) |
| Exchange, restricted resolution, constant or exact reading and truncation | [Mirror](Mirror.lean), [Resolution](Resolution.lean) |

The additive obstruction is verified for natural-valued readings. The real-valued version follows by repeated addition in Proposition 225.3. The formal lower bound for persistent recognition uses the last required offset, and the construction works at every offset through it. The geometric sum in (225.12) follows from the verified recurrence. The physical availability of a grouping, a schedule or a recurrence reference is specified by the enclosure.

## Source declarations

The 23 declarations in [Mirror.lean](Mirror.lean) are shared with [Addendum 224](../Addendum224/Mirror.lean). Each project can be built separately.

### Passage

[`equal_answers`](Passage.lean#L31) · [`tally_iff`](Passage.lean#L37) · [`distinct_totals`](Passage.lean#L52) · [`postprocess`](Passage.lean#L59) · [`join`](Passage.lean#L73) · [`tally_iff_potential`](Passage.lean#L86)

[`potential_iff`](Passage.lean#L98) · [`positive_return`](Passage.lean#L105) · [`full_reset`](Passage.lean#L110) · [`strictly_forward`](Passage.lean#L131) · [`path_forward`](Passage.lean#L134) · [`no_positive_loop`](Passage.lean#L144)

[`once`](Passage.lean#L149) · [`twice`](Passage.lean#L152) · [`diamond_fails`](Passage.lean#L155) · [`no_loop_insufficient`](Passage.lean#L159)

### ReturnPeriod

[`stable_iff_step`](ReturnPeriod.lean#L35) · [`least_witness`](ReturnPeriod.lean#L44) · [`period_exists`](ReturnPeriod.lean#L57) · [`period_unique`](ReturnPeriod.lean#L60) · [`propagate`](ReturnPeriod.lean#L64) · [`multiples`](ReturnPeriod.lean#L69)

[`reduce_offset`](ReturnPeriod.lean#L77) · [`no_shortcut`](ReturnPeriod.lean#L86) · [`offsets_iff`](ReturnPeriod.lean#L97) · [`shift_mod`](ReturnPeriod.lean#L109) · [`tail_iff`](ReturnPeriod.lean#L128) · [`smaller_index`](ReturnPeriod.lean#L134)

[`classification`](ReturnPeriod.lean#L140) · [`classification_exists`](ReturnPeriod.lean#L157) · [`positive_counts`](ReturnPeriod.lean#L168) · [`one_and_several`](ReturnPeriod.lean#L172) · [`one_and_two`](ReturnPeriod.lean#L176) · [`initial_label`](ReturnPeriod.lean#L184)

### Ratio

[`refl`](Ratio.lean#L19) · [`symm`](Ratio.lean#L21) · [`trans`](Ratio.lean#L23) · [`ratio_iff`](Ratio.lean#L33) · [`ratio_kept`](Ratio.lean#L54) · [`count_changed`](Ratio.lean#L58)

[`two_three`](Ratio.lean#L65) · [`repeat_unit`](Ratio.lean#L70) · [`no_tally`](Ratio.lean#L81)

### Enclosing

[`agree_symm`](Enclosing.lean#L25) · [`separates`](Enclosing.lean#L28) · [`adjacent_iff`](Enclosing.lean#L31) · [`covers_separates`](Enclosing.lean#L45) · [`exact_iff_covers`](Enclosing.lean#L53) · [`covers_iff_unbounded`](Enclosing.lean#L75)

[`exact_iff_unbounded`](Enclosing.lean#L85) · [`unbounded_iff_eq`](Enclosing.lean#L89) · [`same_after_extension`](Enclosing.lean#L93) · [`clamp_at`](Enclosing.lean#L99) · [`largest_iff`](Enclosing.lean#L107) · [`bounded_exact`](Enclosing.lean#L114)

[`sufficient_largest_iff`](Enclosing.lean#L132) · [`clamp_sufficient`](Enclosing.lean#L137) · [`sufficient_unbounded_iff`](Enclosing.lean#L141) · [`one_two_shift`](Enclosing.lean#L148) · [`one_two_separates`](Enclosing.lean#L159) · [`one_two_exact`](Enclosing.lean#L167)

[`one_two_unbounded`](Enclosing.lean#L182)

### TwoCuts

[`zero_pos`](TwoCuts.lean#L31) · [`half_lt`](TwoCuts.lean#L36) · [`pos_lt`](TwoCuts.lean#L40) · [`adjacent_freezes`](TwoCuts.lean#L49) · [`full`](TwoCuts.lean#L55) · [`inside`](TwoCuts.lean#L58)

[`two_offsets`](TwoCuts.lean#L66) · [`distinct`](TwoCuts.lean#L73) · [`capacity`](TwoCuts.lean#L91) · [`self_tower`](TwoCuts.lean#L106) · [`whole_only`](TwoCuts.lean#L112) · [`partial_fails`](TwoCuts.lean#L114)

[`nine_example`](TwoCuts.lean#L119)

### Compact

[`range_bound`](Compact.lean#L16) · [`index_lt`](Compact.lean#L59) · [`index_keeps`](Compact.lean#L64) · [`collision_bound`](Compact.lean#L77) · [`prefix_exact`](Compact.lean#L87)

### Finish

[`no_early_repeat`](Finish.lean#L18) · [`prefix_cost`](Finish.lean#L26) · [`necessary`](Finish.lean#L34) · [`stable_cap`](Finish.lean#L47) · [`cap_value`](Finish.lean#L52) · [`cap_remembers`](Finish.lean#L61)

[`enough_remembers`](Finish.lean#L73) · [`sharp`](Finish.lean#L78) · [`cap_enough`](Finish.lean#L86) · [`span_lt`](Finish.lean#L95) · [`remembers_span`](Finish.lean#L112) · [`lower_bound`](Finish.lean#L127)

[`grouped_cap`](Finish.lean#L131) · [`attained`](Finish.lean#L153) · [`three_twice`](Finish.lean#L163)

### Mirror

[`reverse`](Mirror.lean#L38) · [`joined`](Mirror.lean#L43) · [`composed`](Mirror.lean#L49) · [`first_change`](Mirror.lean#L62) · [`second_change`](Mirror.lean#L66) · [`finite_test`](Mirror.lean#L71)

[`reciprocal_of_test`](Mirror.lean#L79) · [`mirror_inverse`](Mirror.lean#L86) · [`product_cleared`](Mirror.lean#L101) · [`pair_count_kept`](Mirror.lean#L107) · [`pair_count_symmetric`](Mirror.lean#L115) · [`pair_count_faithful`](Mirror.lean#L117)

[`reciprocal_iff_pair_count`](Mirror.lean#L122) · [`reciprocal_iff_reading`](Mirror.lean#L127) · [`all_changes_iff_product`](Mirror.lean#L135) · [`phase_symmetric`](Mirror.lean#L148) · [`phase_kept`](Mirror.lean#L153) · [`phase_aliases`](Mirror.lean#L162)

[`nonreciprocal_phase`](Mirror.lean#L167) · [`biased_faithful`](Mirror.lean#L175) · [`biased_kept`](Mirror.lean#L180) · [`biased_asymmetric`](Mirror.lean#L188) · [`nonreciprocal_bias`](Mirror.lean#L192)

### Resolution

[`initial_exact`](Resolution.lean#L15) · [`growth`](Resolution.lean#L19) · [`every_depth`](Resolution.lean#L24) · [`collapse`](Resolution.lean#L29) · [`dichotomy`](Resolution.lean#L34) · [`from_one_two`](Resolution.lean#L40)

[`finite_exchange`](Resolution.lean#L51) · [`self_exchange`](Resolution.lean#L59) · [`cap_diagonal`](Resolution.lean#L70) · [`cap_stable`](Resolution.lean#L77) · [`cap_separates`](Resolution.lean#L82) · [`cap_swap`](Resolution.lean#L87)

[`cap_change`](Resolution.lean#L92) · [`cap_example`](Resolution.lean#L98) · [`cap_no_grouping`](Resolution.lean#L103)

## Independent checks

The project shares the 23 exchange results in the Mirror module with Addendum 224. The manuscript distinguishes a relative calibration from an additive tally of returns.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
