# Addendum 196 theorem index

All named theorems are in namespace `R2D196`. Constructive definitions/equivalences and their inverse laws are also type-checked but are not included in the named-theorem count.

| Section | Theorems | Scope |
|---|---|---|
| 196.1 | `cell_admissible`, `interval_bounds`, `interval_inverse`, `disjoint_intervals_route` | Admissibility of the supplied exact cell certificate, interval translation, inverse and noncollision. Does not formalize the complete maximum-flow algorithm. |
| 196.2 | `boundary_preserved`, `rank_preserved`, `identity_transport`, `coherent_transport` | Exact common-rank transport and coherent composition on explicit equivalences. |
| 196.3 | `matched_boundary`, `original_injective`, `target_injective`, `matched_count`, `matched_optimal`, `matched_exact_if_balanced`, `matched_deficit_sum`, `matched_deficit_twice` | Explicit matched-domain embeddings, finite fiber optimum, exactness and deficit identity (twice the deficit equals sum of both nonnegative directional differences). |
| 196.3 | `joint_capacity_ge_product`, `two_component_gain` | General two-factor min-product inequality, and strict 6 > 4 example. |
| 196.4 | `balanced_counts`, `capacity_power`, `label_partition`, `balanced_fibers`, `balanced_power` | Count recursion on binary label sequences, both count powers, balance and fixed-half count. |
| 196.5 | `swap_not_local` | Two independent Boolean maps cannot realize arbitrary swap. |

Total: 24 named theorems. The binomial aggregation, dynamic-programming and complexity arguments, integer max-flow and cryptographic-reference qualifications are in the mathematical text; the executable diagnostic implementation is not a fully verified Lean solver.
