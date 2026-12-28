# Addendum 231 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-231-when-must-the-background-increase.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

A positive increment is necessary when every successful permitted uniform reading has fewer labels than the first reading. If nondecreasing steps can be freely composed along the indicated paths, sustained necessity in a finite comparison is equivalent to the absence of a reachable cycle of unit steps.

## Scope of verification

The project contains 60 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Existence of an optimum, strictness, equality and the finite capacity bound | [Necessity](Necessity.lean) |
| Eight-case comparison, change of alternatives and inverse maps for both renewals | [Renewal](Renewal.lean) |
| Matching, repeated labels, prescribed margins and the four-row obstruction | [Hall](Hall.lean) |
| Repetition of a unit cycle, the finite window and sustained necessity | [Continuation](Continuation.lean) |

The formalization uses a strict or unit mark for each step of the last theorem. The logarithmic bound follows in the text. The identification of the admissible comparison in muscle and the physical conditions that sustain it require independent evidence.

## Results by section

**231.2 · Renewal**

The comparison includes the constant-answer control, all eight triples and the permitted families.

**231.3–4 · Necessity**

The family contains the successful uniform readings. Existence of an optimum requires a nonempty family.

**231.5 · Hall**

The manuscript uses alternating paths. The Lean proof splits at tight subsets and proves both directions for integer tables by passage to labelled copies.

**231.6 · Renewal**

The two pairs of inverse maps work over any type of auxiliary index.

**231.6 · Necessity**

The capacity bound prohibits an unbounded chain of strict whole increases at fixed total.

**231.7 · Continuation**

An edge mark records a strict increase or a unit step. A reachable cycle yields an explicit run. The opposite implication bounds the gap between increases.

## Source declarations

### Necessity

[`strict_iff`](Necessity.lean#L13) · [`unit_iff`](Necessity.lean#L18) · [`antitone`](Necessity.lean#L29) · [`maximum_bounded`](Necessity.lean#L35) · [`capacity`](Necessity.lean#L52) · [`attained`](Necessity.lean#L60)

[`necessity`](Necessity.lean#L74) · [`strict_run_bound`](Necessity.lean#L82)

### Renewal

[`initial`](Renewal.lean#L15) · [`A_fails`](Renewal.lean#L16) · [`B_succeeds`](Renewal.lean#L22) · [`C_succeeds`](Renewal.lean#L23) · [`control`](Renewal.lean#L24) · [`exhaustive`](Renewal.lean#L32)

[`equal_groups`](Renewal.lean#L38) · [`restricted`](Renewal.lean#L46) · [`extended`](Renewal.lean#L49) · [`increase_forced`](Renewal.lean#L52) · [`grow_left`](Renewal.lean#L73) · [`grow_right`](Renewal.lean#L76)

[`exchange_left`](Renewal.lean#L79) · [`exchange_right`](Renewal.lean#L82) · [`renewal_counts`](Renewal.lean#L86)

### Hall

[`combine`](Hall.lean#L32) · [`split_cuts`](Hall.lean#L42) · [`choose_edge`](Hall.lean#L67) · [`delete_pair`](Hall.lean#L78) · [`pairing_of_cuts`](Hall.lean#L91) · [`neighbor_iff`](Hall.lean#L126)

[`count_monotone`](Hall.lean#L134) · [`coverage_of_pairing`](Hall.lean#L149) · [`cuts_of_coverage`](Hall.lean#L166) · [`marriage`](Hall.lean#L184) · [`length_copies`](Hall.lean#L189) · [`selected_copies`](Hall.lean#L197)

[`copy_membership`](Hall.lean#L206) · [`same_neighbors`](Hall.lean#L215) · [`copy_coverage`](Hall.lean#L226) · [`repeated_marriage`](Hall.lean#L235) · [`total_congr`](Hall.lean#L249) · [`total_mono`](Hall.lean#L254)

[`total_add`](Hall.lean#L262) · [`total_const`](Hall.lean#L270) · [`total_swap`](Hall.lean#L278) · [`selected_margin`](Hall.lean#L290) · [`weighted_of_matrix`](Hall.lean#L309) · [`count_once`](Hall.lean#L334)

[`copies_count`](Hall.lean#L346) · [`copy_origin`](Hall.lean#L351) · [`count_as_sum`](Hall.lean#L355) · [`pair_margin`](Hall.lean#L365) · [`matrix_of_pairing`](Hall.lean#L390) · [`uniform_matrix`](Hall.lean#L428)

[`separated_block`](Hall.lean#L433) · [`four_rows_obstruction`](Hall.lean#L445)

### Continuation

[`collision`](Continuation.lean#L6) · [`within_window`](Continuation.lean#L55) · [`index_bounds`](Continuation.lean#L74) · [`repeat_cycle`](Continuation.lean#L82) · [`infinite_iff`](Continuation.lean#L101)

## Independent checks

The independent enumeration tests 74,954 permitted-pair tables through four rows and four columns. The five projects for Addenda 227–231 contain 315 distinct public theorems in 23 modules.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
