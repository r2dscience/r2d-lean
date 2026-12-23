# R²D Addendum 193 — Experience Is Retained Closure

**Author-approved companion, December 23, 2026.** Software by Josh E. Baker. Canon by Josh E. Baker and Julie A. Ellsworth.

This standalone Lean 4.19.0 project uses only the bundled Standard library. It has 57 explicitly named theorem declarations, all compiled and individually audited. No project-specific axioms or admitted proofs. The independent Python enumeration supplies checks, not additional Lean theorems.

## Reproduce

With Lean 4.19.0 available through Elan or on PATH and Python 3, execute:
```sh
./verify.sh
```
No external mathematical library or remote computation is required. See `Verification.txt` for the clean local run and `Index.md` for declaration links.

## Correspondence
- Sections 193.1–2: `RetainedClosure`, `retained_landscape_changes`, `retained_landscape_persists`, `return_without_retention`, `transient_not_retained`.
- 193.3: `faithful_read_detects`, `constant_read_does_not_detect`, `retained_read_persists`.
- 193.4: `fiber_count_monotone`, `fiber_count_eq_iff`, `fiber_count_strict_iff`, `binary_count_partition`, `fiber_split`.
- 193.5: `recovery_iff`, `read_recovery_implies_retained_recovery`, `retained_and_read_recovery_compose`, `repeated_read_cannot_refine`.
- 193.6: exact counts and examples, from `baseline_counts` through `bias_recovers_retention`, and `extra_comparison_singleton`.
- 193.7: `opposite_actions_block`, `common_action_depends_only_on_retained`, `complete_retention_can_guide_local`, `coarse_read_cannot_guide_local`, `bias_read_can_guide_local`, `complete_retention_cannot_guide_enclosing`, `introspection_cannot_guide_enclosing`, `full_read_ambiguity_not_local_failure`.

The finite record stipulates a matched physical comparison and a finite persistence window. Neither the matching condition nor subjective experience is proved by the mathematical model. The experience postulate and physical mapping remain distinct from the counting results. The four-case model specifies independent continuation requirements as part of the admitted enclosing comparison; it does not assume that the count alone produces those requirements.

The author-approved source text (before pinned repository links are added) is included in `text/`. The approved historical six-file alignment patch and review note are in `alignment/`. Refer to the canon for the published revision and rendered book.

All rights reserved; see LICENSE.
