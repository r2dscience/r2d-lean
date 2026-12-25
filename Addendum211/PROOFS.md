# Proof index for Addendum 211

The [manuscript](text/addendum-211-retained-closure-and-the-readability-of-consciousness.md) has 14 numbered theorems and six corollaries. Each module below is imported by [R2D211.lean](R2D211.lean). Prefix the indicated names with the project and module names, for example `R2D211.Links.reference_iff` and `R2D211.Whole.Crossing.same_observations`. The [axiom audit](verification/axioms.txt) lists the 126 complete names, including lemmas. The [regression file](Tests.lean) is separate.

## Conventions

Booleans label the alternatives 0 and 1. A complete case, the boundary comparison on it and the investigator’s report are distinct arguments. Equality of a report has no implication about the physical admissibility of a substitution. The Lean types specify the cases and permitted tests being counted. The book’s empirical and interpretive premises enter in the text.

## The crossing and its continuations

| Result | Lean declarations | Scope |
|---|---|---|
| §§211.1–2 | [Links](R2D211/Links.lean) · `sharp`, `ambiguous` and the first three [examples](Tests.lean) | Both matchings of the two positive lists are possible. The native classification, closure, retention and functional criterion are specified in the manuscript. |
| 211.1 | [Partners](R2D211/Partners.lean) · `common_choice` | Existence of a total response rule is equivalent to a common goal-compatible action on every occupied read class. The response type is nonempty. |
| 211.1.1 | [Whole](R2D211/Whole.lean) · `common_act`, `refinement_needed`, `common_without_identification` | A sole added record must separate equal base readings with disjoint action sets if a successful rule exists. A common first response need not identify a case. |
| 211.2 | [Links](R2D211/Links.lean) · `two_links`, `reference_iff`, `cancellation`, `direct_only`. [Route](R2D211/Route.lean) · `use_iff`, `follows_iff`, `bypass_iff`, `ordinary_agree`, `one_cross_incomplete`, `shared_first_action` | Both binary reference records are covered. The crossed entries are hypotheses about admitted comparisons. |
| 211.3 | [Links](R2D211/Links.lean) · `sharp`, `ends`, `exactly_two`, `three_and_two` | The four cell counts are feasible exactly on the stated interval. The allocation to indexed observations is given in the text and independently enumerated through six settings. |
| 211.3.1 | [Links](R2D211/Links.lean) · `forces_route`, `ambiguous`. [Pairing](R2D211/Pairing.lean) · `exact_range`, `lower_attained`, `upper_attained`, `forced_signal`, `four_cases` | Conditions for positive overlap, sharp disagreement bounds and parity. The two uses of the same arithmetic have different input meanings. |
| 211.4 | [Whole](R2D211/Whole.lean) · `Crossing.same_observations`, `Crossing.same_margins_and_overlap`, `Crossing.different_at_realized_history`, `Crossing.missing_comparison` | The two controllers agree on all ordinary entries and the full reference row at zero, with different dependences at one. |
| 211.4.1 | [Completions](R2D211/Completions.lean) · `extends_observations`, `recover_bits`, `recover_table`, `all_tables`, `sixteen`, `histogram` | Bijection between the admitted completions and four freely chosen bits. The counts for zero through three settings are 2, 6, 6, 2. The independent enumeration exhausts all 65,536 binary families. |
| 211.5 | [Partners](R2D211/Partners.lean) · `left`, `right`, `full_reuse`, `report_count`, `counts_for_both`. [Common](R2D211/Common.lean) · `word_cover`, `word_once`, `word_count` | Singleton partners force injective separate reports. Full recovery and the exact number of distinct report values are proved for arbitrary finite size including zero. |

## The enclosing comparison and the observer

| Result | Lean declarations | Scope |
|---|---|---|
| 211.6 | [Boundary](R2D211/Boundary.lean) · `implements_iff`, `no_internal_memory_iff`, `can_supply_from_outside`, `usable_separation` | A record supports an unrestricted lookup exactly when it separates all conflicting histories on the admitted domain. The minimum-color interpretation and three-history example use the definition of a proper coloring in the text. |
| 211.7 | [Boundary](R2D211/Boundary.lean) · `Aircraft.all_flights` | The two placements of the deterministic controller have equal finite logs for every adaptive choice of conditions. Flight paths follow in the text under common airframe dynamics. |
| 211.7.1 | [Boundary](R2D211/Boundary.lean) · `Aircraft.local_attribution` | Holding the imported command fixed, two local states with different outputs distinguish the placements in the stated fixture. |
| 211.8 | [Whole](R2D211/Whole.lean) · `factors`, `readable_without_whole_invariance`, `whole_invariance_without_readability`. [Inquiry](R2D211/Inquiry.lean) · `identifies_iff` | Exact factorization for both maps and two witnesses of logical independence on a declared four-case domain. |
| 211.9 | [Common](R2D211/Common.lean) · `chain_iff`, `questions_iff`, `question_count`, `bridge`, `local_answer`, `no_global_answer` | Chain invariance and an exhaustive, duplicate-free list of common binary functions for any exact and onto numbering of the components. Includes the three-case example. |
| 211.10 | [Counts](R2D211/Counts.lean) · `test`, `refinement`. [Grouped](R2D211/Grouped.lean) · `sum_eq_tally`, `binary_refinement`. [Partners](R2D211/Partners.lean) · `grouped_zero`, `grouped_with_boundary`. [Inquiry](R2D211/Inquiry.lean) · `postprocess` | The grouped sum equals the direct opposed-pair tally. Equality to zero, exact loss after refinement, and the conjunction with boundary invariance are formalized. Use each candidate once for the distinct-case count. Repetition counts indexed entries. |

## Limits of inquiry

| Result | Lean declarations | Scope |
|---|---|---|
| 211.11 | [Locality](R2D211/Locality.lean) · `domain_exact`, `domain_once`, `all_pair_counts`, `joint_playback`, `joint_cue`, `agreement_counts` | Exact enumeration at each present bit. All measured pairs agree, and the counts of the joint relation are eight and four. |
| 211.11.1 | [Locality](R2D211/Locality.lean) · `responses_agree_iff`, `separated_flip`, `equal_histories`, `passive_histories`, `test_iff` | One admitted departure from the coupling suffices. On the restricted domain the deterministic histories agree under adaptive trials. |
| 211.12 | [OneTrial](R2D211/OneTrial.lean) · `opposite_pair_separable`, `any_single_entry_ambiguous`, `no_single_rule`, `common_comparison`, `unmatched`, `two_conflicts`. [Inquiry](R2D211/Inquiry.lean) · `no_guarantee_iff` | Every opposed pair admits a distinguishing entry, yet neither single entry permits a universal verdict. The order of quantifiers matters. |
| 211.13 | [Inquiry](R2D211/Inquiry.lean) · `full_profile_iff`, `finite_witnesses`, `finite_list_iff`, `adaptive_iff_profile`, `finite_plan_iff` | Compatible tests of one candidate. A finite covering list of cases permits selection of finitely many witnesses. |
| 211.13.1 | [Inquiry](R2D211/Inquiry.lean) · `Trigger.all_tests_settle`, `Trigger.null_has_mimic`, `Trigger.no_terminating_plan`, `Trigger.positive_settled` | All profiles suffice while no terminating plan always succeeds. A positive result can be locally decisive. |
| 211.14 | [Inquiry](R2D211/Inquiry.lean) · `settled_at_iff`, `failure_iff_some`, `every_record_iff`, `replacement_iff`, `must_change_key` | Distinguishes ambiguity at one record from ambiguity at every record. An opposite case must change the comparison defining the property. The selected map need not be an executable physical transformation. |

Sections 211.17–18 concern physical interpretation. They use separately cited observations and engineering designs. A proof of the implications of the stated comparisons cannot determine by itself whether a particular system realizes those comparisons or what it feels like to do so.
