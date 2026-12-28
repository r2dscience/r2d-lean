# Addendum 232 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-232-what-must-a-fixed-area-distinguish.md) · [Theorem index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

## Formal results

[All named declarations and their dependencies](verification/theorems.csv)

### 232.1–2 · The two passages and Proposition 232.1

An attained reading has a decoder precisely when equal readings give equal response rows.

[five_returns](Profiles.lean#L90) · [decoder_iff](Profiles.lean#L140) · [redundant_readout](Profiles.lean#L75)

### 232.3 · Uniform renewal

The four labels and two disagreement answers are counted at every width. The inverse of the renewal uses the last digit of the nonempty word.

[triples_exhaustive](Renewals.lean#L218) · [word_membership](Renewals.lean#L201) · [pair_identifies](Renewals.lean#L229) · [readsD_cases](Renewals.lean#L234) · [group_sizes](Renewals.lean#L244) · [renewal_count](Renewals.lean#L252) · [undo_step](Renewals.lean#L30) · [step_undo](Renewals.lean#L34) · [strictly_distinct](Renewals.lean#L192)

### 232.4 · Theorem 232.1

The report includes the exposed triples and fresh digits from the current cut onward. Input lists may contain repetitions.

[expose_step](Renewals.lean#L57) · [expose_run](Renewals.lean#L61) · [trace_eq](Renewals.lean#L67) · [report_eq](Renewals.lean#L74) · [test_count_eq](Renewals.lean#L80)

### 232.5 · Theorem 232.2

An arbitrary word followed by its parity and zero gives a common exposed end. Removing the two outside digits recovers the input.

[count_example](Renewals.lean#L258) · [run_last](Renewals.lean#L90) · [input_length](Renewals.lean#L106) · [parity_append](Renewals.lean#L109) · [endpoint_formula](Renewals.lean#L115) · [endpoint_exposed](Renewals.lean#L121) · [recover_word](Renewals.lean#L125) · [endpoint_injective](Renewals.lean#L129) · [common_future](Renewals.lean#L135) · [words_length](Renewals.lean#L144) · [member_length](Renewals.lean#L149) · [words_distinct](Renewals.lean#L160) · [endpoint_family](Renewals.lean#L176) · [background_after_block](Renewals.lean#L195)

### 232.6 · Theorem 232.3 and Corollary 232.1

Actual input words are paired with opposite endings. Each ending is indexed by the opening it completes. Under this indexing equal indices express complementarity.

[double_opp](Pairings.lean#L16) · [separates](Pairings.lean#L21) · [current_insufficient](Pairings.lean#L31) · [full_path_obstruction](Pairings.lean#L45) · [paired_iff](Pairings.lean#L58) · [paired_eq](Pairings.lean#L71) · [full_test](Profiles.lean#L101) · [distinct_rows](Pairings.lean#L76) · [word_suffices](Pairings.lean#L120)

### 232.7 · Theorem 232.4

At each fixed other record the rows enumerate the different profiles. The finite bound is sharp for unrestricted assignments. The paired version admits a separate record of c values.

[profile_bound](Profiles.lean#L156) · [code_list_bound](Profiles.lean#L8) · [alphabet_iff](Profiles.lean#L32) · [capacity](Profiles.lean#L111) · [paired_capacity](Pairings.lean#L82) · [one_mark_auxiliary](Profiles.lean#L133)

### 232.8 · Proposition 232.2

The two inverse maps cover every binary assignment. The pattern theorem uses actual lists of the prescribed length.

[value_bound](Catalogue.lean#L19) · [digits_length](Catalogue.lean#L26) · [value_digits](Catalogue.lean#L31) · [digits_value](Catalogue.lean#L43) · [decode_length](Catalogue.lean#L58) · [encode_decode](Catalogue.lean#L61) · [decode_encode](Catalogue.lean#L65) · [selected_mark](Pairings.lean#L86) · [binary_pattern](Pairings.lean#L100) · [address_iff](Profiles.lean#L123) · [configuration_iff](Profiles.lean#L129) · [four_positions](Area.lean#L11)

### 232.9 · Theorem 232.5

Each bound on positions gives a uniform bound on the reports available at every cut. Individual steps can decrease.

[no_bounded_area](Area.lean#L23) · [paired_growth](Area.lean#L36) · [fixed_supply_fails](Area.lean#L41) · [eventually_impossible](Profiles.lean#L118)

### 232.10 · Equations (232.11)–(232.14)

The proofs cover factorization, equal areas at distinct states, the four counts, changes in size and the separate bound on cases per mark.

[factorization](Area.lean#L49) · [equal_area_different_states](Area.lean#L54) · [common_change](Area.lean#L61) · [growth_factors](Area.lean#L14) · [row_bound](Area.lean#L67) · [fixed_pair_unbounded](Area.lean#L77)

## Scope of verification

The finite theorems use counts in a common unit. The manuscript evaluates the logarithms and the isotropic square-root relation. The physical identification of the receiving background, the area unit and the allowable spatial configurations requires independent evidence.

[Checks by opening length](verification/checks.csv) · [Enumerations](verification/checks.txt) · [Audit](verification/axioms.txt) · [Build](verification/run.txt)
