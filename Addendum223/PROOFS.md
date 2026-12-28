# Addendum 223 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-223-what-is-duration.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

Two passages can share the same endpoint counts and differ in elapsed duration. Pairing the opposed increments within each uniform segment determines which contributions accumulate along the passage.

## Scope of verification

The project contains 98 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Uniform integer relabelling, orientation and agreement on longer windows | [Calibration](Calibration.lean) |
| Reciprocal product, two-segment comparison and endpoint obstruction | [TemporalArea](TemporalArea.lean) |
| Finite profile agreements, squared deficit and the additional count | [Paired](Paired.lean) |
| Concatenation, sufficient records and loss of order | [Carry](Carry.lean) |
| Common readings, cancellation and polynomial bounds for one interval | [Overlap](Overlap.lean) |
| Equal outer readings and unequal durations for whole-count examples | [Window](Window.lean) |

The real uniqueness argument, differentiation, integration, general sampling bounds, optimal spacing and physical interpretation are supplied in the text.

## Source declarations

### Calibration

[`zero`](Calibration.lean#L32) · [`add`](Calibration.lean#L36) · [`neg`](Calibration.lean#L43) · [`multiple`](Calibration.lean#L49) · [`generate`](Calibration.lean#L63) · [`consecutive`](Calibration.lean#L70)

[`step_affine`](Calibration.lean#L74) · [`interval`](Calibration.lean#L96) · [`affine_uniform`](Calibration.lean#L101) · [`uniform_iff`](Calibration.lean#L106) · [`orientation`](Calibration.lean#L113) · [`same_ratio`](Calibration.lean#L127)

[`from_ratio`](Calibration.lean#L133) · [`same_unit_iff`](Calibration.lean#L140) · [`both_increasing`](Calibration.lean#L154) · [`every_even_anchor`](Calibration.lean#L157) · [`two_step`](Calibration.lean#L161) · [`odd_split`](Calibration.lean#L165)

[`one_window_insufficient`](Calibration.lean#L169)

### TemporalArea

[`recover`](TemporalArea.lean#L26) · [`factor_four`](TemporalArea.lean#L31) · [`invariant`](TemporalArea.lean#L36) · [`complete`](TemporalArea.lean#L46) · [`same_interval`](TemporalArea.lean#L55) · [`common_reference`](TemporalArea.lean#L60)

[`square_nonnegative`](TemporalArea.lean#L67) · [`minimum`](TemporalArea.lean#L73) · [`minimum_iff`](TemporalArea.lean#L79) · [`root_preserved`](TemporalArea.lean#L95) · [`cross_obstruction`](TemporalArea.lean#L100) · [`gap_expand`](TemporalArea.lean#L111)

[`gap_factor`](TemporalArea.lean#L119) · [`positive_factor`](TemporalArea.lean#L133) · [`pooling_bound`](TemporalArea.lean#L141) · [`pooling_equality`](TemporalArea.lean#L152) · [`two_pairings`](TemporalArea.lean#L176) · [`same_times`](TemporalArea.lean#L180)

[`endpoint_obstruction`](TemporalArea.lean#L194)

### Paired

[`sq_nonneg`](Paired.lean#L33) · [`sq_zero`](Paired.lean#L39) · [`minor_sq`](Paired.lean#L42) · [`against_formula`](Paired.lean#L52) · [`gram`](Paired.lean#L62) · [`against_nonneg`](Paired.lean#L74)

[`minors_nonneg`](Paired.lean#L80) · [`upper`](Paired.lean#L85) · [`against_zero`](Paired.lean#L90) · [`minors_zero`](Paired.lean#L101) · [`upper_eq_iff`](Paired.lean#L111) · [`pooled`](Paired.lean#L116)

[`reversed`](Paired.lean#L124) · [`reversal_difference`](Paired.lean#L132)

### Carry

[`square`](Carry.lean#L33) · [`twice_le`](Carry.lean#L39) · [`valid_segment`](Carry.lean#L53) · [`cross`](Carry.lean#L58) · [`valid_join`](Carry.lean#L69) · [`join_empty`](Carry.lean#L75)

[`associative`](Carry.lean#L78) · [`order_lost`](Carry.lean#L81) · [`time_add`](Carry.lean#L84) · [`mixed_add`](Carry.lean#L89) · [`gap`](Carry.lean#L93) · [`lowest_station`](Carry.lean#L101)

[`block_bound`](Carry.lean#L117) · [`join_tight`](Carry.lean#L131) · [`segment_mixed`](Carry.lean#L140) · [`two_stations`](Carry.lean#L152) · [`endpoint_iff`](Carry.lean#L158) · [`three_tests`](Carry.lean#L169)

[`continuation_iff`](Carry.lean#L176) · [`invisible_duration`](Carry.lean#L190) · [`invisible_order`](Carry.lean#L197)

### Overlap

[`decomposition`](Overlap.lean#L23) · [`reverse_decomposition`](Overlap.lean#L31) · [`excess_nonnegative`](Overlap.lean#L40) · [`excess_zero`](Overlap.lean#L48) · [`defect`](Overlap.lean#L58) · [`common_iff`](Overlap.lean#L64)

[`total_scale`](Overlap.lean#L73) · [`pooled_totals`](Overlap.lean#L90) · [`loss`](Overlap.lean#L95) · [`read_le_pooled`](Overlap.lean#L101) · [`equality_iff`](Overlap.lean#L108) · [`opposite_sides_iff`](Overlap.lean#L114)

[`same_margins`](Overlap.lean#L126) · [`outer_comparisons`](Overlap.lean#L130) · [`central_comparison`](Overlap.lean#L133) · [`pooled_example`](Overlap.lean#L136) · [`separating_interval`](Overlap.lean#L144) · [`gap_identity`](Overlap.lean#L157)

[`gap_bound`](Overlap.lean#L162) · [`square_identity`](Overlap.lean#L168)

### Window

[`below`](Window.lean#L15) · [`above`](Window.lean#L31) · [`invisible`](Window.lean#L47) · [`roots`](Window.lean#L53) · [`distinct`](Window.lean#L60)

## Independent checks

The manuscript treats the integral for accumulated duration and the real sampling bounds. The verification retains the finite arithmetic assumptions at each comparison.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
