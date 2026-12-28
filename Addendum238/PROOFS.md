# Proof map for Addendum 238

[Manuscript](text/addendum-238-three-modes-and-the-pauli-principle.md) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

The proofs separate the two roles of the mode comparison. Theorem 238.1 classifies the possible occupation laws under separate composition and the common transfers. Theorem 238.2 uses the same-orbital singlet as a physical input to select the binary law. Theorem 238.3 uses the disappearance of repeated words and preservation of zero by a summed change of one entry.

The structure `Rank.Modes` records the existence and proportionality tests implied by the product dimension, together with isolated transfers and cancellation. `Rank.Three` adds the local three-mode comparisons and the distinction of integer multiples of a nonzero vector. The inequalities on dimensions and the obstruction at a last occupancy are proved from those hypotheses. The complex vector-space interpretation, the general exterior-product identity, the identification with physical spin and the spectroscopic assignments are in the manuscript.

The [source index](verification/theorems.csv) gives fully qualified names and foundational dependencies. Each link below goes to the corresponding declaration.

## [Words.lean](Words.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.2 | The catalogues in (238.2) agree on separate counts and simultaneous relabeling. They disagree on repetition. | [`catalogues` (88)](Words.lean#L88) |
| §238.3 | Linearity of a summed change and expansion at the first letter. | [`add` (23)](Words.lean#L23), [`zero` (32)](Words.lean#L32), [`split_two` (37)](Words.lean#L37) |
| §238.3 | The two mixed commutations and the reverse difference in (238.5), tested on arbitrary integer readings. | [`disjoint_ends` (54)](Words.lean#L54), [`reverse_difference` (64)](Words.lean#L64) |

## [Returns.lean](Returns.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.4 | Positive multiples and additive comparisons. | [`one_copy` (32)](Returns.lean#L32), [`add_copies` (34)](Returns.lean#L34), [`mul_copies` (42)](Returns.lean#L42), [`Additive.map_copies` (52)](Returns.lean#L52) |
| §238.4 | The isolated return and injectivity with cancellation. | [`reverse_forward` (62)](Returns.lean#L62), [`isolated_injection` (71)](Returns.lean#L71) |
| §238.4 | All four entries of the table in (238.8). | [`four_returns` (87)](Returns.lean#L87), [`return_table` (120)](Returns.lean#L120) |

## [TransferCount.lean](TransferCount.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.4 | Cross products for proportional columns and determinant (238.10). | [`rank_one_cross` (15)](TransferCount.lean#L15), [`products` (24)](TransferCount.lean#L24), [`determinant` (34)](TransferCount.lean#L34), [`cross_iff_one` (39)](TransferCount.lean#L39) |
| §238.5 | A decreasing sequence with the endpoint constraint. | [`at_most_one` (65)](TransferCount.lean#L65), [`last_is_one` (70)](TransferCount.lean#L70), [`stable` (80)](TransferCount.lean#L80) |
| §238.5 | The two alternatives and the case of an absent occupation. | [`dichotomy` (91)](TransferCount.lean#L91), [`absent_forces_binary` (107)](TransferCount.lean#L107) |
| §238.5 | Sufficiency of both sequences for the arithmetic conditions. | [`binary_admitted` (115)](TransferCount.lean#L115), [`repeatable_admitted` (125)](TransferCount.lean#L125), [`classification` (130)](TransferCount.lean#L130) |

## [Rank.lean](Rank.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.4 | Proportional return columns imply the cross-product equation. | [`proportional_cross` (23)](Rank.lean#L23) |
| §238.4 | Nonvanishing at an isolated mode. | [`isolated_return` (62)](Rank.lean#L62), [`copies_zero` (66)](Rank.lean#L66), [`isolated_nonzero` (71)](Rank.lean#L71) |
| §238.4 | Dimension inequality (238.6) from the product tests. | [`dimension_step` (81)](Rank.lean#L81), [`dimension_bound` (105)](Rank.lean#L105), [`decreasing` (110)](Rank.lean#L110) |
| §238.5 | A last occupancy forces a proportionality. This proves the hypotheses of the arithmetic classification. | [`last_cross` (152)](Rank.lean#L152), [`transfer_laws` (177)](Rank.lean#L177) |
| §238.5 | Classification and finite capacity from local three-mode hypotheses. | [`alternatives` (181)](Rank.lean#L181), [`finite_capacity` (184)](Rank.lean#L184) |
| §238.7 | The singlet excludes two and all higher occupations. A repeated mode makes the product dimension zero in every finite record. | [`singlet_excludes_two` (115)](Rank.lean#L115), [`singlet_binary` (125)](Rank.lean#L125), [`singlet_record` (194)](Rank.lean#L194) |

## [Models.lean](Models.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.5 | Scalar coefficients for the unrestricted and binary domains. | [`unrestricted_balance` (40)](Models.lean#L40), [`unrestricted_relations` (45)](Models.lean#L45), [`binary_edge` (49)](Models.lean#L49), [`binary_balance` (54)](Models.lean#L54), [`binary_relations` (60)](Models.lean#L60) |
| §238.6 | Formula (238.13), its support and the two-mode identity (238.14). | [`shifted_min` (71)](Models.lean#L71), [`shifted_support` (75)](Models.lean#L75), [`shifted_back` (79)](Models.lean#L79), [`shifted_balance` (88)](Models.lean#L88) |
| §238.6 | The third mode distinguishes the two orders for every capacity above one. | [`shifted_source_witness` (100)](Models.lean#L100), [`shifted_three_fails` (110)](Models.lean#L110) |
| §238.6 | Failure of simple truncation. | [`clipped_returns` (118)](Models.lean#L118), [`clipped_fails` (124)](Models.lean#L124) |

## [Exchange.lean](Exchange.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.7 | Preservation of zero for a transfer on responses. Terms retaining both marked occurrences vanish. | [`of_response_map` (41)](Exchange.lean#L41), [`drop_prefix` (49)](Exchange.lean#L49), [`transfer_zero` (63)](Exchange.lean#L63) |
| §238.7 | Arbitrary intervening words and the sign of a transposition in (238.16). | [`two_positions` (77)](Exchange.lean#L77), [`exchange_sum` (89)](Exchange.lean#L89), [`exchange_sign` (97)](Exchange.lean#L97) |

## [Spin.lean](Spin.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.8 | Both spin expressions in (238.18) for arbitrary integer readings. | [`first_route` (29)](Spin.lean#L29), [`second_route` (34)](Spin.lean#L34) |
| §238.8 | Gram matrix, squared area and the denominator-cleared overlap in (238.19). | [`gram` (45)](Spin.lean#L45), [`square_area` (48)](Spin.lean#L48), [`overlap` (53)](Spin.lean#L53) |

## [Atoms.lean](Atoms.lean)

| Section | Result | Named theorem and source line |
|:---|:---|:---|
| §238.9 | Sorting preserves multiplicities. Equal sorted lists imply equality for every projection. | [`put_perm` (51)](Atoms.lean#L51), [`sort_perm` (61)](Atoms.lean#L61), [`by_sort` (77)](Atoms.lean#L77) |
| §238.9 | One-electron projections in the two subshell types. | [`s_modes` (86)](Atoms.lean#L86), [`p_modes` (88)](Atoms.lean#L88) |
| §238.9 | Two helium configurations and two carbon configurations. | [`helium_same` (92)](Atoms.lean#L92), [`helium_distinct` (96)](Atoms.lean#L96), [`carbon_same` (101)](Atoms.lean#L101), [`carbon_distinct` (107)](Atoms.lean#L107) |
| §238.10 | Full nitrogen distribution and both positive spin slices of (238.21). | [`nitrogen_three` (114)](Atoms.lean#L114), [`nitrogen_high` (123)](Atoms.lean#L123), [`nitrogen_half` (125)](Atoms.lean#L125) |
| §238.10 | Capacity sum (238.23) for all shell indices. | [`shell_capacity` (132)](Atoms.lean#L132) |
