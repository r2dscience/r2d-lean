# Addendum 224 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-224-what-makes-a-return-a-clock.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

Two recurrence classes admit a common calibration when all matched counts are positive multiples of a single coprime pair. Exchanging directed readings forces reciprocal factors when the comparison distinguishes the balanced counts used in the exchange.

## Scope of verification

The project contains 101 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Reduced groups, common weights and the finite obstruction to additive replacement | [Primitive](Primitive.lean) |
| Complete conversion tables, consistency and uniqueness up to scale | [Rates](Rates.lean) |
| Exchange, product preservation, converse and failures of the hypotheses | [Mirror](Mirror.lean) |
| Equivalence of the clock, exchange and repeated comparison tests | [Correspondence](Correspondence.lean) |
| Joint calibration of the two raw factors and numerical examples | [Joint](Joint.lean) |
| Rational lower and upper tests and bounds on the square root of two | [Bracket](Bracket.lean) |

The extensions to partial conversion tables, the representation of additive bijections, approximation by groups of references, the sparse comparison and the real limits are established in the text. Application to a physical clock requires identification of the representative returns, the available cuts and the common calibration.

## Source declarations

### Primitive

[`blocks_pos`](Primitive.lean#L32) · [`recover_first`](Primitive.lean#L35) · [`recover_second`](Primitive.lean#L38) · [`first_pos`](Primitive.lean#L41) · [`second_pos`](Primitive.lean#L44) · [`scale`](Primitive.lean#L47)

[`primitive`](Primitive.lean#L50) · [`unique`](Primitive.lean#L55) · [`common_left`](Primitive.lean#L64) · [`common_right`](Primitive.lean#L69) · [`extend_profile`](Primitive.lean#L74) · [`common_profile`](Primitive.lean#L84)

[`same_primitive_iff`](Primitive.lean#L90) · [`common_weights_iff`](Primitive.lean#L103) · [`coherent_additive`](Primitive.lean#L121) · [`defect_zero`](Primitive.lean#L131) · [`defect_unchanged`](Primitive.lean#L135) · [`divides_defect`](Primitive.lean#L141)

[`serial_divides_defect`](Primitive.lean#L146) · [`bounded_if_incoherent`](Primitive.lean#L151) · [`one_test`](Primitive.lean#L155) · [`serial_iff`](Primitive.lean#L167) · [`period_factorization`](Primitive.lean#L179) · [`family_iff`](Primitive.lean#L186)

[`duration_units`](Primitive.lean#L200) · [`coherent_example`](Primitive.lean#L207) · [`false_positive`](Primitive.lean#L213) · [`swapped_example`](Primitive.lean#L218)

### Rates

[`refl`](Rates.lean#L36) · [`symm`](Rates.lean#L37) · [`trans`](Rates.lean#L39) · [`mul_right`](Rates.lean#L49) · [`comm`](Rates.lean#L60) · [`assoc`](Rates.lean#L63)

[`mul_left`](Rates.lean#L66) · [`right_unit`](Rates.lean#L71) · [`inverse`](Rates.lean#L74) · [`coincidence_iff`](Rates.lean#L87) · [`necessary`](Rates.lean#L101) · [`anchored`](Rates.lean#L108)

[`coherent_iff`](Rates.lean#L111) · [`diagonal`](Rates.lean#L115) · [`reversed`](Rates.lean#L120) · [`rescale`](Rates.lean#L125) · [`relative_unique`](Rates.lean#L131) · [`common_factor`](Rates.lean#L137)

[`two_ne_one`](Rates.lean#L146) · [`no_absolute_unit`](Rates.lean#L150) · [`bad_pairwise`](Rates.lean#L162) · [`bad_triangle`](Rates.lean#L167) · [`bad_no_calibration`](Rates.lean#L172)

### Mirror

[`reverse`](Mirror.lean#L38) · [`joined`](Mirror.lean#L43) · [`composed`](Mirror.lean#L49) · [`first_change`](Mirror.lean#L62) · [`second_change`](Mirror.lean#L66) · [`finite_test`](Mirror.lean#L71)

[`reciprocal_of_test`](Mirror.lean#L79) · [`mirror_inverse`](Mirror.lean#L86) · [`product_cleared`](Mirror.lean#L101) · [`pair_count_kept`](Mirror.lean#L107) · [`pair_count_symmetric`](Mirror.lean#L115) · [`pair_count_faithful`](Mirror.lean#L117)

[`reciprocal_iff_pair_count`](Mirror.lean#L122) · [`reciprocal_iff_reading`](Mirror.lean#L127) · [`all_changes_iff_product`](Mirror.lean#L135) · [`phase_symmetric`](Mirror.lean#L148) · [`phase_kept`](Mirror.lean#L153) · [`phase_aliases`](Mirror.lean#L162)

[`nonreciprocal_phase`](Mirror.lean#L167) · [`biased_faithful`](Mirror.lean#L175) · [`biased_kept`](Mirror.lean#L180) · [`biased_asymmetric`](Mirror.lean#L188) · [`nonreciprocal_bias`](Mirror.lean#L192)

### Correspondence

[`same_equation`](Correspondence.lean#L13) · [`same_primitive`](Correspondence.lean#L16) · [`weights_iff_label`](Correspondence.lean#L22) · [`all_joins_iff_product`](Correspondence.lean#L29) · [`finite_join_iff_product`](Correspondence.lean#L35) · [`exchanged_row`](Correspondence.lean#L41)

### Joint

[`raw_test`](Joint.lean#L17) · [`square_injective`](Joint.lean#L24) · [`unique_ratio`](Joint.lean#L49) · [`adjusted_units`](Joint.lean#L54) · [`local_pair`](Joint.lean#L71) · [`joint_iff`](Joint.lean#L84)

[`factorization`](Joint.lean#L95) · [`calibrated_example`](Joint.lean#L103) · [`raw_example`](Joint.lean#L109) · [`one_changed`](Joint.lean#L113)

### Bracket

[`scaled_product`](Bracket.lean#L21) · [`lower_bound`](Bracket.lean#L29) · [`upper_bound`](Bracket.lean#L35) · [`witness`](Bracket.lean#L43) · [`lower_iff`](Bracket.lean#L47) · [`upper_iff`](Bracket.lean#L53)

[`total`](Bracket.lean#L59) · [`meet`](Bracket.lean#L64) · [`balanced_match`](Bracket.lean#L69) · [`strict_bracket`](Bracket.lean#L73) · [`finer_bracket`](Bracket.lean#L79)

## Independent checks

The manuscript treats the approach to balance when the available reference changes are dense, and gives a counterexample for a restricted set of changes.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
