# Addendum 220 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-220-why-three.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

Two classifications allow at most three kinds of change between distinct joint answers. The smallest exchange preserving each alternative’s number of partners acts on four alternatives. When both endpoints remain readable without order, the three contributions attain the magic angle together.

## Scope of verification

The project contains 54 public theorems and five private helpers. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Incidence balance, one loss and the two possible exchanges | [Trade](Trade.lean), [Limits](Limits.lean) |
| Four answers, profiles, cleared angular equality, erasure of the partner and the orbital exchange | [Pairs](Pairs.lean) |
| Local square bound and equality after summation | [Balance](Balance.lean) |
| Row bound, size obstruction and small class patterns | [Sharp](Sharp.lean) |
| Transitive single exchange and unique binary completion | [Exchange](Exchange.lean), [Triad](Triad.lean) |
| Six alternatives and the arithmetic consequence of threshold redistribution | [Limits](Limits.lean) |

The independent enumeration on two through eight alternatives gives six extremal ordered pairs of partitions on four alternatives under local balance. Removing that condition adds six on three alternatives. It also checks the cyclic examples for one through forty separation classes. The identification of the partitions from the incidence counts, the general cyclic family, the angular evaluation and the correspondence with physical comparisons are developed in the text.

## Source declarations

### Trade

[`pairing_cases`](Trade.lean#L51) · [`two_losses`](Trade.lean#L108) · [`two_losses_of_counts`](Trade.lean#L143)

**Private helpers**

[`two`](Trade.lean#L27) · [`three`](Trade.lean#L39) · [`edge_flip`](Trade.lean#L77) · [`edge_symm`](Trade.lean#L82) · [`matching_of_joined`](Trade.lean#L87)

### Limits

[`one_loss`](Limits.lean#L11) · [`larger_trade`](Limits.lean#L28) · [`common_changes`](Limits.lean#L34) · [`transitive_hexagon`](Limits.lean#L39) · [`three_remaining_per_point`](Limits.lean#L45) · [`different_completions`](Limits.lean#L51)

[`pair_classification`](Limits.lean#L60) · [`unequal_totals`](Limits.lean#L72) · [`projected_power`](Limits.lean#L81)

### Pairs

[`catalogue`](Pairs.lean#L28) · [`balanced`](Pairs.lean#L52) · [`three_balanced_questions`](Pairs.lean#L56) · [`exactly_one_preserved`](Pairs.lean#L66) · [`four_changes_per_reading`](Pairs.lean#L70) · [`six_unordered_labels`](Pairs.lean#L84)

[`profiles`](Pairs.lean#L98) · [`recover_whole`](Pairs.lean#L105) · [`disjoint_pairs`](Pairs.lean#L113) · [`counts`](Pairs.lean#L121) · [`magic_equality`](Pairs.lean#L125) · [`exchange_218`](Pairs.lean#L139)

[`recover_cells`](Pairs.lean#L145) · [`origin_counts`](Pairs.lean#L160)

### Balance

[`size_cons`](Balance.lean#L21) · [`sum_step`](Balance.lean#L28) · [`disjoint_size`](Balance.lean#L47) · [`square_bound`](Balance.lean#L62) · [`size_pos`](Balance.lean#L94) · [`local_gap`](Balance.lean#L102)

[`aggregate_iff`](Balance.lean#L116)

### Sharp

[`class_bound`](Sharp.lean#L11) · [`quarter`](Sharp.lean#L27) · [`only_three_or_four`](Sharp.lean#L51) · [`four_pattern`](Sharp.lean#L68) · [`three_pattern`](Sharp.lean#L71)

### Exchange

[`splits_everywhere`](Exchange.lean#L33) · [`two_labels`](Exchange.lean#L40) · [`left_cell`](Exchange.lean#L53) · [`joint_injective`](Exchange.lean#L62) · [`fixed_witnesses`](Exchange.lean#L71) · [`exactly_four`](Exchange.lean#L85)

### Triad

[`realizes_bit`](Triad.lean#L45) · [`reflects`](Triad.lean#L54) · [`full_square`](Triad.lean#L72) · [`cell_bijection`](Triad.lean#L87) · [`change_independent`](Triad.lean#L104) · [`every_change`](Triad.lean#L116)

[`exactly_one_preserved`](Triad.lean#L128) · [`agreement_completes`](Triad.lean#L143) · [`third_unique`](Triad.lean#L152) · [`agreement_sufficient`](Triad.lean#L179)

## Independent checks

The independent enumeration covers pairs of partitions on two through eight alternatives. The text develops the geometric interpretation and the orbital application.

[Check program](checks.py) · [Results](verification/partitions.csv) · [Run record](verification/run.txt)
