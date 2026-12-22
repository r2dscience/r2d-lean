# Proofs by section — Addendum 186

[Full theorem index](Index.md) · [Verification record](Verification.txt) · [Axiom audit](receipts/Audit.log)

The approved addendum source snapshot is included in `text/`. The scope of the Lean development is the mathematical encoding, not physical law or the correctness of every archived model translation.

| Addendum | Module | Named results |
|---|---|---|
| 186.1 · Theorem 186.1 | [Continuation](R2DFormalGen/Continuation.lean) | `compose_exact`, `compose_assoc` |
| 186.2 · Theorem 186.2 | [Continuation](R2DFormalGen/Continuation.lean) | `substitute_in_any_future`, `all_futures_iff` |
| 186.2 · (186.6) | [BoundaryComposition](R2DFormalGen/BoundaryComposition.lean) | `sufficient_read_iff`, `necessary_distinction` |
| 186.3 | [Continuation](R2DFormalGen/Continuation.lean), [BoundaryComposition](R2DFormalGen/BoundaryComposition.lean) | `shared_context_counterexample`, `shared_profile_exact` |
| 186.3 · projection criterion | [Profiles](R2DFormalGen/Profiles.lean) | `join_contains`, `join_exact_iff`, `radial_nonrectangular`, `radial_projection_exact` |
| 186.3 · (186.8–9) | [BambooCounts](R2DFormalGen/BambooCounts.lean) | `fiber_iff`, `fiber_count`, `fiber_rise`, `fiber_fall`, `triangular_sum_closed` |
| 186.3 · finite bamboo example | [Profiles](R2DFormalGen/Profiles.lean) | `radial_grid_counts`, `squareFiberSum_closed`, `center_diagonal_disjoint`, `center_sufficient_read_injective` |
| 186.4 · support versus weights | [Continuation](R2DFormalGen/Continuation.lean) | `same_support_different_count`, `weighted_future_iff` |
| 186.4 · Theorem 186.3 | [BoundaryComposition](R2DFormalGen/BoundaryComposition.lean) | `conditional_native_count`, `native_count_of_equiv`, `weighted_assoc` |
| 186.5 · (186.12–14) | [Continuation](R2DFormalGen/Continuation.lean), [Profiles](R2DFormalGen/Profiles.lean) | `bilayer_profile`, `bilayer_receiver_profile`, `bilayer_joint_iff`, `bilayer_grid_counts` |
| 186.6 · symbolic primitives | [Continuation](R2DFormalGen/Continuation.lean), [BoundaryComposition](R2DFormalGen/BoundaryComposition.lean) | `eliminate_eq`, `eliminate_closed`, `eliminate_open`, `eliminate_mixed_left`, `eliminate_mixed_right` |
| 186.6 · sign interpretation | [Compatibility](R2DFormalGen/Compatibility.lean), [Profiles](R2DFormalGen/Profiles.lean) | real sign rules, `paper_angle`, `positive_strain`, `zero_damage` |
| 186.6 · finite exclusion soundness | [Compatibility](R2DFormalGen/Compatibility.lean) | `replay_sound`, `exclusion_sound` |
| 186.6 · 375 encoded exclusions | `R2DFormalGen/Certificates00.lean` through `Certificates14.lean` | `verified0` through `verified374`; `excluded0` through `excluded374` |

## Hypotheses, interpretations and boundaries

- The profile theorem assumes full joint compatibility factors over the shared boundary. It is not a general assertion that two projections of an arbitrary joint relation can be joined exactly. `join_exact_iff` supplies the rectangular-fiber test in that case.
- The future-test theorem quantifies over all relational tests on the stated domain. If a boundary restricts the allowable tests, only the distinctions separated by those tests need survive.
- The finite count formula explicitly assumes a bijection between the enclosing native domain and the disjoint dependent union of conditional products; a marginal count or Boolean profile is insufficient. Weighted associativity is purely algebraic; native semantics require those bijections at each recursive cut.
- The bamboo fiber proof counts one first-width label for each compatible width pair, using uniqueness of the second width. The rising and falling sizes yield the sum of squares, for which the polynomial identity is proved with its denominator cleared. The concrete 20-grid count is checked separately.
- Bilayer lemmas use integer-scaled strains, in units of 10^-4, and a synthetic receiver bound. They prove elimination of the common temperature and the downstream high-layer strain, not the empirical correctness of the model or every encoded equation.
- Sign certificates prove impossibility for the recorded finite sign relations. The independent model-to-rule translator is outside the kernel. Projection audits and timing benchmarks are computational tests, not additional Lean theorems.
