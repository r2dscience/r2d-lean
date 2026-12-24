# R²D Addendum 202 — Theorem index

The five numbered manuscript results are formalized in five groups, with **18 new named theorems** in `R2D202.lean`. The included, unchanged `R2D200.lean` supplies the earlier native count identities and limit. These inherited theorems are dependencies and are not counted as new Addendum 202 theorems.

| Manuscript result | Principal Lean theorem | Supporting Lean theorems and exact scope |
|---|---|---|
| 202.1 — Common-reference symmetry does not imply continuation neutrality | `R2D202.common_background_not_neutral` | `pair_count`, `left_marginal_count`, `right_marginal_count`, `pair_translation`, `pair_reversal`, `diagonal_common`: general additive-group pair-domain cardinality, both marginal counts, both symmetries and diagonal admission; concrete ZMod 6 counts 18 and 12. `excess_log_exact` proves the logarithmic decomposition. |
| 202.2 — Asymptotic continuation neutrality | `R2D202.asymptotic_neutrality` | `defect_log_bound`, `excess_bound`: finite absolute log-ratio bound and its finite sum; limiting suppression given finite N/m limit and vanishing mK/L. |
| 202.3 — Reclassification neutrality | `R2D202.reclassification_count` | `receivingEquiv` constructs the quotient-by-kernel equivalence with the receiving domain; finite cardinality equality does not assume equal fibers. |
| 202.4 — Common admissible reference | `R2D202.common_section_count` | `common_section_surjective` constructs a preimage of every entire joint native realization using a fixed compatible background reference, without any product requirement on the complete continuation relation. |
| 202.5 — Receiving logarithmic comparison | `R2D202.receiving_log_limit` | `plus_card`, `ref_card`, `receiving_log_exact`: finite native joint assignment domains; quotient cardinalities and exact relative log; conditional transfer of the native label-count limit. |

The group-count proof uses an explicit equivalence; the reclassification proof uses a quotient equivalence, not equal extension counts. The limit theorem uses the inherited Addendum 200 native limit. The schema permits a different complete continuation relation at every resolution and for both native comparison domains.

Equation (202.14), the explicit all-resolution cyclic-set construction, and the special one-excess scaling examples are established in the manuscript (and tested where finite). They are not counted as additional separate Lean theorems. The quarter identity is inherited from `R2D200.horizon_quarter`, audited alongside the new results. No physical entropy law, geometric convergence result, or horizon identification has been introduced as a Lean axiom. The normalized receiving-count limit, native comparison-domain selection, common compatible section, receiving identity, physical calibration and absolute reference remain explicit conditions.
