# Addendum 229 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-229-does-the-background-count-the-returns.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

At eight switches, a background count of 20 can reach 80 in either two or three returns. In the specified family of split comparisons, eight is the smallest fixed ensemble permitting equal products with different tallies.

## Scope of verification

The project contains 89 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Paired positions, finite resolution and the supplementary phase | [Phases](Phases.lean) |
| Whole paths, least ensemble and the complete interval of possible tallies | [Eight](Eight.lean), [Minimality](Minimality.lean) |
| Necessary and sufficient midpoint capacity and repeated substitution | [Decisions](Decisions.lean), [Substitution](Substitution.lean) |
| Growth and the equivalence of order with a common increment | [Growth](Growth.lean), [Calibration](Calibration.lean) |

The last two modules state the ordered additive laws and the Archimedean and division hypotheses used in the proofs. The interpretation of that coordinate as a logarithm and the physical identification of a switch comparison are supplied in the text.

## Results by section

**229.2, 229.8 · Phases**

The two positions implement binary grouping. The additional phase example locates the missing condition for substitution at arbitrary cuts.

**229.3–5 · Eight**

Both paths can be scaled by every positive whole factor. Mixtures realize all lengths in the indicated interval.

**229.4 · Minimality**

Equal products are written after clearing denominators. Exact exponents give the restrictions on arbitrary nonnegative count vectors. The independent Python program also checks the displayed determinants.

**229.5–6 · Decisions**

The lower bound allows arbitrary labels and a decoder receiving the common suffix. The residue construction works online.

**229.7 · Substitution**

Total joining and compatibility of the final readings suffice. Labels may be assigned independently at each background under the same finite bound.

**229.9 · Growth**

Only the supplementary answers at the starting background need have finite capacity in the fixed-factor result.

**229.10 · Calibration**

The additive coordinate is abstract. The proof states the order, Archimedean and division hypotheses used to compare positive repetitions.

## Source declarations

### Phases

[`one_more_level`](Phases.lean#L14) · [`coarsen`](Phases.lean#L19) · [`both_positions`](Phases.lean#L23) · [`neighbors`](Phases.lean#L29) · [`finite_resolution`](Phases.lean#L33) · [`positions`](Phases.lean#L36)

[`collision`](Phases.lean#L39) · [`finite_separation`](Phases.lean#L43) · [`pairs`](Phases.lean#L50) · [`paired_iff`](Phases.lean#L57) · [`exact_with_phase`](Phases.lean#L66) · [`failure_of_substitution`](Phases.lean#L72)

### Eight

[`join`](Eight.lean#L20) · [`passage_A`](Eight.lean#L29) · [`passage_B`](Eight.lean#L32) · [`schedule_path`](Eight.lean#L40) · [`schedule_length`](Eight.lean#L56) · [`count_formula`](Eight.lean#L62)

[`exact_interval`](Eight.lean#L67) · [`boundary_identifies_length`](Eight.lean#L83) · [`step_unique`](Eight.lean#L93) · [`path_unique`](Eight.lean#L98) · [`interval_at_endpoint`](Eight.lean#L110) · [`four_places`](Eight.lean#L123)

[`four_place_backgrounds`](Eight.lean#L126)

### Minimality

[`Exact.mul`](Minimality.lean#L9) · [`Exact.pow`](Minimality.lean#L19) · [`Exact.le`](Minimality.lean#L27) · [`Exact.unique`](Minimality.lean#L40) · [`table2`](Minimality.lean#L48) · [`size2`](Minimality.lean#L51)

[`table3`](Minimality.lean#L62) · [`size3`](Minimality.lean#L66) · [`table4`](Minimality.lean#L77) · [`size4`](Minimality.lean#L82) · [`table5`](Minimality.lean#L102) · [`size5`](Minimality.lean#L108)

[`table6`](Minimality.lean#L126) · [`size6`](Minimality.lean#L133) · [`table7`](Minimality.lean#L166) · [`size7`](Minimality.lean#L174) · [`table8`](Minimality.lean#L201) · [`size8`](Minimality.lean#L210)

[`lengths`](Minimality.lean#L243)

### Decisions

[`copies_append`](Decisions.lean#L20) · [`copies_bound`](Decisions.lean#L25) · [`replicated`](Decisions.lean#L30) · [`word_length`](Decisions.lean#L38) · [`word_copies`](Decisions.lean#L42) · [`tally_formula`](Decisions.lean#L45)

[`target_iff`](Decisions.lean#L51) · [`continuation_iff`](Decisions.lean#L60) · [`same_completions_iff`](Decisions.lean#L70) · [`range_bound`](Decisions.lean#L87) · [`necessary`](Decisions.lean#L129) · [`register_update`](Decisions.lean#L147)

[`register_bound`](Decisions.lean#L151) · [`residue_iff`](Decisions.lean#L154) · [`scan`](Decisions.lean#L164) · [`final_test`](Decisions.lean#L175) · [`sufficient`](Decisions.lean#L184) · [`sharp_decision_bound`](Decisions.lean#L195)

### Substitution

[`compatible_of_product`](Substitution.lean#L17) · [`mix_count`](Substitution.lean#L50) · [`mix_background`](Substitution.lean#L56) · [`one_fiber`](Substitution.lean#L70) · [`test_of_supplement`](Substitution.lean#L92) · [`obstruction`](Substitution.lean#L119)

[`uniform_iff_exact`](Substitution.lean#L125) · [`no_uniform_test`](Substitution.lean#L136)

### Growth

[`cannot_be_constant`](Growth.lean#L20) · [`negative_escapes`](Growth.lean#L30) · [`positive_increment`](Growth.lean#L44) · [`strict_and_unbounded`](Growth.lean#L60)

### Calibration

[`one_rep`](Calibration.lean#L37) · [`rep_zero`](Calibration.lean#L40) · [`add_reps`](Calibration.lean#L45) · [`mul_reps`](Calibration.lean#L51) · [`rep_sum`](Calibration.lean#L57) · [`rep_lt`](Calibration.lean#L65)

[`rep_inj`](Calibration.lean#L79) · [`positive_rate`](Calibration.lean#L90) · [`ordered_multiples`](Calibration.lean#L100) · [`exclude_larger`](Calibration.lean#L108) · [`repeats_of_join`](Calibration.lean#L126) · [`order_iff_calibration`](Calibration.lean#L139)

[`three_odd`](Calibration.lean#L175) · [`product_unique`](Calibration.lean#L180) · [`exact_without_order`](Calibration.lean#L207)

## Independent checks

The calculation checks 8,191 mixtures of the two complete passages and 349,524 arrangements for the completion test. The physical interpretation of the return unit is specified separately.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
