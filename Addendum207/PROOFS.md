# Counting theorems in Addendum 207

Each linked file defines a namespace under `R2D207`. For example, the precise three-peer area criterion is `R2D207.Inference.area_region`. [Audit.lean](Audit.lean) lists all the qualified names. The table identifies the main statements and the intermediate claims needed to interpret them.

| Manuscript | Lean source | Main declarations |
|---|---|---|
| §207.2, occurrence and occupancy | [Occupancy](R2D207/Occupancy.lean) | `marks`, `total_preserved` |
| Theorem 207.1 and the replay result | [Observation](R2D207/Observation.lean) | `factor_iff`, `no_postprocessing`, `replay_iff` |
| Corollary 207.1 | [Occupancy](R2D207/Occupancy.lean) | `push_total`, `single_project`, `total_iff` |
| Theorem 207.2 | [Histories](R2D207/Histories.lean) | `history_count`, `fiber_count`, `two_peers`, `all_words`, `word_count`, `extension_ratio` |
| §§207.4–5, tags and Theorem 207.3 | [Limit](R2D207/Limit.lean) and [Histories](R2D207/Histories.lean) | `tagged_count`, `tags_vs_words`, `level_count`, `collision_count`, `collision_fraction`, `coefficient_formula`, `three_and_four` |
| Theorem 207.3, Wallis comparison | [Limit](R2D207/Limit.lean) | `wallis_identity`, `ratio_step`, `coefficient_limit`, `lower_step`, `lower_limit`, `nested`, `pi_bounds` |
| Theorem 207.4, arbitrary binary peers | [Catalogs](R2D207/Catalogs.lean) | `kernel_iff`, `difference`, `recovery`, `omitted_zero`, `parity_recovers`, `uniform_iff`, `law_mean`, `law_omission` |
| §§207.6–7, exact integer count and normalization | [Triangles](R2D207/Triangles.lean) | `finite_tables_iff`, `finite_table_count`, `finite_normalization`, `uniform_iff`, `one_statistic_iff`, `pair_scores` |
| Theorem 207.5, geometry | [Rays](R2D207/Rays.lean) | `radii`, `third_turn`, `oriented_determinant`, `triangle_formula`, `binary_triangle`, `rescaled_triangle` |
| Theorem 207.5, distribution and moments | [Triangles](R2D207/Triangles.lean) | `equal_pair_counts`, `disjoint_values`, `area_separates`, `C_distribution`, `mean_cells`, `second_moment`, `variance_cells`, `variance_of_uniform` |
| §207.8, the two recovery procedures | [Triangles](R2D207/Triangles.lean) | `linked_cell`, `linked_injective`, `square_recovers`, `variance_recovers` |
| Theorem 207.6 | [Observation](R2D207/Observation.lean) and [Inference](R2D207/Inference.lean) | `minimax`, `best_iff`, `sigma_bounds`, `sigma_minimax` |
| Theorem 207.7 | [Overlap](R2D207/Overlap.lean) | `forced_geometric`, `geometric_rule`, `matching_counterexample` |
| Theorem 207.8 and signed extension | [Overlap](R2D207/Overlap.lean) | `deficit_identity`, `overlap_sharp`, `uniform_saturation`, `preserved_overlap`, `signed_range`, `signed_bound`, `uniform_disk_iff` |
| §§207.9–10, signs and positivity | [Catalogs](R2D207/Catalogs.lean), [Signs](R2D207/Signs.lean) and [States](R2D207/States.lean) | `parity_compl`, `sign_rule`, `variance_sign`, `block_iff`, `entries` |
| Theorem 207.9, witnesses | [States](R2D207/States.lean) | `sparse_pos`, `sparse_state`, `sparse_flat`, `sparse_diag`, `sparse_flip` |
| Theorem 207.9, bounds and attainability | [Regions](R2D207/Regions.lean) | `disk`, `odd_iff`, `even_iff`, `odd_minimum`, `even_minimum`, `three_and_four` |
| Theorem 207.10, both directions and sharp error | [Inference](R2D207/Inference.lean) | `code_bijective`, `encoded_parity`, `observed_eq`, `variance_in_state`, `area_region`, `exact_interval`, `conditional_minimax`, `certain_variance` |
| §207.13, finite grid | [Grid](R2D207/Grid.lean) | `row`, `disk_count`, `square_count`, `scaled`, `odd_grid`, `even_grid` |
| §207.13, finite trace | [Signs](R2D207/Signs.lean) | `commutator_trace`, `finite_obstruction` |

## Reading the assumptions

- In Histories and Limit, the parameter r counts the peers other than A and B. Thus N = 2 + r. The collision calculation weights each attainable word once. The Wallis coefficient and its nested bounds refer to this choice of count domain. The two endpoint limits establish uniqueness by the squeeze theorem.
- Catalogs represents a word by its set of marked places. Triangles uses a triple of Boolean values. Inference proves that converting between these representations preserves parity. The test for a further linear statistic applies to any fixed set of one-peer omissions containing at least two different tables.
- The three-ray, two-distance comparison is specified in advance. Area is measured in units of the squared reference length. For the three-peer uniform pair record, the minimax theorem in §207.8 estimates the standard deviation. The conditional theorem in §207.12 estimates the variance. Both concern exact means under the stated constraints.
- The common-weight uniqueness statement uses integer counts. The real-valued overlap identity admits arbitrary finite lists of nonnegative weights with positive total. It uses ordered pairs of indices.
- States uses a real symmetric kernel of trace one whose quadratic form is nonnegative on every real vector. Flatness specifies a normalized identity after each one-peer omission. Regions proves both an upper bound and existence, with that flatness constraint imposed on the witnesses. The proof of the disk bound uses an equivalent sum of two-coordinate inequalities. The manuscript uses the exact overlap deficit.
- Iterating omissions, passage to complex states for the two real signs, the continuous grid limit, translation differentiation, and the physical interpretation are arguments in the text. The finite counts and the Wallis limit are machine checked. The assertions concern the mathematical comparison defined in the manuscript. They supply no orbital equations of motion.

## Continuity with Addendum 206

The four results `wallis_identity`, `ratio_step`, `coefficient_limit` and `lower_step` in Limit adapt the proofs in [Addendum 206 at revision fdf0556](https://github.com/r2dscience/r2d-lean/tree/fdf055673c3148617b3a37a3c8f613e6e07d1465/Addendum206/R2D206) to the coefficient calculated from the image of the history map. This project can be checked without a local checkout of Addendum 206.
