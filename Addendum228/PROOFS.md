# Addendum 228 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-228-what-must-a-return-renew.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

When the same factor carries every viable count into a viable count at the next cut, the count in units of the minimum required for continuation cannot decrease. A repeatable five-switch pattern can still contain a decreasing step.

## Scope of verification

The project contains 91 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Joint count, minima, reverse inclusion and strictness | [Requirements](Requirements.lean) |
| Required units, path composition and both cycle criteria | [Paths](Paths.lean), [Cycles](Cycles.lean) |
| Repeated patterns and admissibility at every cut | [Rounds](Rounds.lean) |
| General switch products, squares and the complete four- and five-switch tests | [Switches](Switches.lean), [Experiments](Experiments.lean) |

Passage to logarithmic coordinates, scaling to an arbitrary real lower bound and the identification of a particular physical requirement are treated in the text.

## Results by section

**228.1–4 · Requirements**

Grouping is conditional on a common realized domain. An order adjunction represents positive scaling and division for the infimum comparison.

**228.5–6 · Paths**

The least viable unit has the divisibility property of the least common multiple over all finite walks.

**228.7 · Cycles**

Finite directed graphs may have parallel edges. The lower-bound version represents rational intermediate sizes with a lower bound of one.

**228.7–8 · Rounds**

The argument tests every initial segment and the reduced complete multiplier.

**228.8 · Switches**

The switch product and the square criterion hold at general ensemble size.

**228.9 · Experiments**

The sign classifications quantify over all orientation functions on the indicated interior positions.

**228.10 · Requirements**

Strictness requires a distinguished return at the stipulated receiver.

## Source declarations

### Requirements

[`infimum_transfer`](Requirements.lean#L16) · [`uniform_total`](Requirements.lean#L31) · [`double_count`](Requirements.lean#L41) · [`joint`](Requirements.lean#L47) · [`exchange`](Requirements.lean#L50) · [`minimum_step`](Requirements.lean#L52)

[`normalized`](Requirements.lean#L59) · [`composition`](Requirements.lean#L68) · [`sign`](Requirements.lean#L77) · [`renewed`](Requirements.lean#L80) · [`same_factor`](Requirements.lean#L84) · [`reverse_iff`](Requirements.lean#L88)

[`proper_iff`](Requirements.lean#L96) · [`strict_tally`](Requirements.lean#L111) · [`distinguishes`](Requirements.lean#L122) · [`two_min`](Requirements.lean#L140) · [`three_min`](Requirements.lean#L145) · [`six_up`](Requirements.lean#L150)

[`six_down`](Requirements.lean#L154) · [`six_round`](Requirements.lean#L158)

### Paths

[`num_pos`](Paths.lean#L28) · [`den_pos`](Paths.lean#L33) · [`num_append`](Paths.lean#L38) · [`den_append`](Paths.lean#L43) · [`follows`](Paths.lean#L55) · [`minimum_chain`](Paths.lean#L61)

[`pattern_sign`](Paths.lean#L68) · [`cancel_coprime`](Paths.lean#L81) · [`reduced_iff`](Paths.lean#L86) · [`fits_iff`](Paths.lean#L109) · [`least_exists`](Paths.lean#L111) · [`least_viable`](Paths.lean#L121)

[`common_unit`](Paths.lean#L124) · [`viable_iff`](Paths.lean#L130) · [`common_multiple`](Paths.lean#L142) · [`carry_path`](Paths.lean#L153) · [`unit_factor`](Paths.lean#L169) · [`cycle_whole`](Paths.lean#L176)

### Cycles

[`prepend`](Cycles.lean#L21) · [`drop_cycle`](Cycles.lean#L26) · [`split_at`](Cycles.lean#L32) · [`separate`](Cycles.lean#L44) · [`reduce_path`](Cycles.lean#L53) · [`walk_edges`](Cycles.lean#L72)

[`simple_den`](Cycles.lean#L83) · [`all_simple_suffice`](Cycles.lean#L101) · [`whole_from_simple`](Cycles.lean#L111) · [`whole_iff`](Cycles.lean#L117) · [`powers`](Cycles.lean#L129) · [`power_gap`](Cycles.lean#L139)

[`upper_bound`](Cycles.lean#L156) · [`bounded_both`](Cycles.lean#L167) · [`floor_cycle`](Cycles.lean#L171) · [`floor_from_simple`](Cycles.lean#L179) · [`floor_iff`](Cycles.lean#L186)

### Rounds

[`reduced_power`](Rounds.lean#L11) · [`no_denominator`](Rounds.lean#L18) · [`powers_whole`](Rounds.lean#L27) · [`all_rounds_iff`](Rounds.lean#L56) · [`tally`](Rounds.lean#L75) · [`single_factors_fail`](Rounds.lean#L84)

[`joined_factors`](Rounds.lean#L89)

### Switches

[`product_pos`](Switches.lean#L26) · [`product_dvd`](Switches.lean#L33) · [`hi_pos`](Switches.lean#L45) · [`lo_pos`](Switches.lean#L47) · [`A_pos`](Switches.lean#L50) · [`C_pos`](Switches.lean#L57)

[`U_pos`](Switches.lean#L64) · [`repeats_iff`](Switches.lean#L71) · [`telescoping`](Switches.lean#L75) · [`straight_square`](Switches.lean#L90) · [`always_one`](Switches.lean#L96) · [`factor_flip`](Switches.lean#L99)

[`combine`](Switches.lean#L104) · [`flipped_product`](Switches.lean#L112) · [`signed_square`](Switches.lean#L119) · [`integral_square`](Switches.lean#L128) · [`repeated_square`](Switches.lean#L139)

### Experiments

[`four_iff`](Experiments.lean#L11) · [`five_iff`](Experiments.lean#L18) · [`four_first`](Experiments.lean#L28) · [`five_first`](Experiments.lean#L32) · [`four_values`](Experiments.lean#L42) · [`five_values`](Experiments.lean#L45)

[`four_cuts`](Experiments.lean#L48) · [`four_failure`](Experiments.lean#L53) · [`four_single_inversions`](Experiments.lean#L59) · [`five_cuts`](Experiments.lean#L64) · [`five_decrease`](Experiments.lean#L70) · [`decreasing_first_all_rounds`](Experiments.lean#L76)

## Independent checks

The distinction between a positive lower bound and an indivisible unit is tested on 3,969 two-type systems. The switch checks cover 4,094 assignments of orientation.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
