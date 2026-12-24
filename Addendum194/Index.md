# Theorem index — Addendum 194

| Manuscript claim | Checked source |
|---|---|
| 194.1 Hall replacement criterion | `hall_exact`, `deficit_zero_iff` |
| Deficit and exception capacity | `deficit_le_iff`, `padded_neighbors`, `padded_card`, `exception_budget_iff`, `optimal_exception_budget`, `deficit_le_size`, `inl_admitted_iff` |
| 194.2 optimal partial matching | `partial_matching_upper`, `optimal_partial_matching` |
| Deterministic view-count discrepancy | `event_deficit_bound`, `mem_visible`, `visible_upper`, `visible_attainment`, `optimal_view_count_gap` |
| 194.3 finite directed obstruction | `no_total_strict_advance` |
| Exact losses on directed counters | `counter_success_card`, `counter_failure_card`, `one_exception_binary` |
| Multiple chains, arithmetic lower bound | `min_add_bound`, `chain_failure_bound` |
| 194.4 joint replacement | `jointEquiv` definition with verified inverses; `joint_retains_label`, `joint_card` |
| Failure of composing marginal projections | `same_left_projection`, `same_right_projection`, `parity_disjoint` |
| 194.5 recovery obstruction conditional on product relation | `correct_transcripts_disjoint` |
| Common decoder score / approximate recovery | `conditional_test_bound`, `recovery_error_count_bound` |

**Scope.** For uniform equal-sized finite source and target domains,
the integer gap in `optimal_view_count_gap` is N times total variation
from the uniform target when the output is a deterministic account
(including explicit failure). The manuscript gives the elementary
normalization argument and the lower bound for randomized replacement.
The weighted-class compression, path-decomposition and protocol-rectangle
derivations are in the text; Lean checks the stated conditional counting
consequences. The approximate correctness result is checked as a scaled
integer common-score inequality, not as a measure-theoretic theorem.
No efficiency, hardness, protocol correctness or obfuscation claim is proved.
