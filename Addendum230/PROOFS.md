# Addendum 230 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-230-what-survives-the-same-background-increase.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

The occupied positions of a joint table determine which answers remain readable in both classifications. Five four-switch comparisons give the same ratio of 9/4 and attain every possible maximum from one through four common answers.

## Scope of verification

The project contains 45 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Chains, component labels, survival and the finest common reading | [CommonAnswers](CommonAnswers.lean) |
| Balance by answer, divisibility, both upper bounds and attainable group sizes | [GroupBounds](GroupBounds.lean) |
| Pair tables, five joint constructions, exact component sizes and maxima | [SwitchTables](SwitchTables.lean) |

The unrestricted arithmetic of the group sizes is formalized separately from the test of permitted incidence in Addendum 231. The physical assignment of native multiplicities to leg counts and of group sizes to the receiving background remains an independent requirement.

## Results by section

**230.1–2 · CommonAnswers**

A chain of rows uses shared positive columns. Every column is attained. The component labels give the attainable maximum.

**230.3–4 · GroupBounds**

The bounds follow from counting the same cases by answer. Unrestricted regrouping verifies the arithmetic of the feasible group sizes.

**230.5–7 · SwitchTables**

Sites are numbered from zero in Lean. The six rows follow the order in the text. The five constructions verify all margins, profiles and exact maxima.

## Source declarations

### CommonAnswers

[`chain_symm`](CommonAnswers.lean#L27) · [`constant_on_chains`](CommonAnswers.lean#L33) · [`survival_iff`](CommonAnswers.lean#L40) · [`same_component`](CommonAnswers.lean#L53) · [`component_survives`](CommonAnswers.lean#L63) · [`factor_through_components`](CommonAnswers.lean#L79)

[`list_cover`](CommonAnswers.lean#L88) · [`onto_bound`](CommonAnswers.lean#L104) · [`maximum_of_components`](CommonAnswers.lean#L113) · [`chains_from_hubs`](CommonAnswers.lean#L126) · [`components_from_hubs`](CommonAnswers.lean#L142) · [`maximum_from_hubs`](CommonAnswers.lean#L149)

[`enumerate_distinct`](CommonAnswers.lean#L160) · [`finite_components`](CommonAnswers.lean#L198) · [`maximum_iff_components`](CommonAnswers.lean#L215)

### GroupBounds

[`total_add`](GroupBounds.lean#L15) · [`total_const`](GroupBounds.lean#L23) · [`total_swap`](GroupBounds.lean#L31) · [`total_congr`](GroupBounds.lean#L43) · [`selected_total`](GroupBounds.lean#L52) · [`balance_by_answer`](GroupBounds.lean#L72)

[`reduced_groups`](GroupBounds.lean#L90) · [`group_units`](GroupBounds.lean#L103) · [`common_divisor`](GroupBounds.lean#L127) · [`gcd_scale`](GroupBounds.lean#L137) · [`regrouping_iff`](GroupBounds.lean#L145) · [`attain_group_bound`](GroupBounds.lean#L155)

[`total_lower`](GroupBounds.lean#L159) · [`answer_bounds`](GroupBounds.lean#L170) · [`indicator_once`](GroupBounds.lean#L189) · [`total_group_sizes`](GroupBounds.lean#L208) · [`uniform_table_bounds`](GroupBounds.lean#L225) · [`fixed_total_limit`](GroupBounds.lean#L243)

[`every_index`](GroupBounds.lean#L255) · [`indices_distinct`](GroupBounds.lean#L258) · [`finite_answer_bound`](GroupBounds.lean#L272)

### SwitchTables

[`one_reference`](SwitchTables.lean#L52) · [`certified`](SwitchTables.lean#L82) · [`uu_table`](SwitchTables.lean#L102) · [`vu_table`](SwitchTables.lean#L118) · [`uv_table`](SwitchTables.lean#L134) · [`linked_table`](SwitchTables.lean#L150)

[`vv_table`](SwitchTables.lean#L166) · [`all_maxima`](SwitchTables.lean#L182) · [`joint_count`](SwitchTables.lean#L198)

## Independent checks

The checks include 3,042 comparisons of answer profiles and initial group sizes. Identifying the ratio with a realized loss requires the additional correspondence specified in the manuscript.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
