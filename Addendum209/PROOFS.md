# Proof index for Addendum 209

The [manuscript](text/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md) numbers results by theorem. Section 209.1 gives the opening example, the fifteen theorems occupy §§209.2–16, and §209.17 gives the interpretation. Each module below is imported by [R2D209.lean](R2D209.lean). Prefix each declaration with the project and module names, as in `R2D209.Kepler.joint`. The [audit](verification/axioms.txt) lists the complete names.

## Conventions

The text measures turns modulo one. The continuous Lean proofs use Real.Angle in radians. A full turn is represented by 2π and a half turn by π. Finite clocks use residues modulo the indicated number of places. A doubled mark is a separate report. The pair of a sum and a difference is the ordinary marked record. A presentation retains both inputs.

The complex pair has unit total squared magnitude. The sign on the second component fixes the direction convention in (209.19). The focus formulas divide position by the common size. The closed-turn calculation uses integer windings.

## Which distinctions survive replacement?

| Result | Formal declarations | Scope |
|---|---|---|
| 209.1 and opening table | [Kepler](R2D209/Kepler.lean) · `opening`, `four_total`, `radius`, `area` | Exact samples, four-mark sum, squared radius and oriented determinant with derivatives substituted. The receiving measure, differentiation and integration are explained in §209.2. |
| 209.2 | [Marks](R2D209/Marks.lean) · `read_twice`, `root`, `onto`, `same`, `report_iff`, `two_records` | Surjectivity and both successive equivalence relations on continuous marks. |
| 209.3 and 209.3.1 | [Kepler](R2D209/Kepler.lean) · `separation`, `gap_lower`, `attained`, `quarter_gap`, `optimal`, `separate`, `joint` | The worst-case bound is attained. The optimal delays for positive size and eccentricity are precisely the two quarter turns. Equal reports and samples are equivalent to equal ordinary records. |
| 209.4 | [Grid](R2D209/Grid.lean) · `inputs`, `ordinary`, `separate`, `fiber`, `marked_fiber_count`, `reports_fiber_count`, `shift_free` · [Lift](R2D209/Lift.lean) · `lifts`, `same_parity`, `liftable`, `pullback`, `odd_bijective` | Counts on the full even grid, the equal-parity restriction for lifting the ordinary grid and the odd-clock comparison. |
| 209.5 | [Marks](R2D209/Marks.lean) · `shift_first`, `shift_second`, `commute`, `collision`, `no_projection`, `update_iff`, `shift_descends`, `reset_fails` | Two actions and their intersection. The criterion for replacing one entry with the other held fixed is necessary and sufficient. |
| 209.6 | [Kepler](R2D209/Kepler.lean) · `equal_min`, `partner_iff`, `separate_iff`, `independent`, `finite_partners` · [Grid](R2D209/Grid.lean) · `fixed_second`, `fixed_first` | On any additive commutative group with a unique reading at zero, recovery from separate reports is equivalent to injectivity of each report. Lean proves the continuous specialization and counts the images of both reports on the finite clock. The grid lemmas also give cancellation for the ordinary record. |

## Which clock extends across the completed family?

| Result | Formal declarations | Scope |
|---|---|---|
| 209.7 | [Winding](R2D209/Winding.lean) · `zero_iff`, `same_class`, `normal_form`, `endpoint_relations`, `parity_agrees` | The quotient of the two integer turns by the two specified disappearing loops has exactly two classes. Section 209.8 derives the relations geometrically and applies van Kampen. |
| 209.8 | [Winding](R2D209/Winding.lean) · `winding`, `degrees`, `unique_refinement` · [Charts](R2D209/Charts.lean) · `constant`, `degree_iff`, `choices`, `select_hopf` | With real transition lifts and disk-origin changes of zero winding, compatibility is equivalent to the degree equation. Lean proves both directions and enumerates the positive solutions. Passage to the lifts and classification by gluing are in §209.9. |
| 209.9 | [Hopf](R2D209/Hopf.lean) · `norm_identity`, `shares`, `on_sphere`, `phase_fiber`, `onto`, `north_lift`, `south_lift`, `chart_change`, `doubled_chart`, `direction_equator`, `same_marked`, `two_presentations` | Algebraic Hopf map, exact phase fibers, explicit local representatives, change of phase on the overlap, squared change and antipodal identification. The bundle interpretation is in §§209.9–10. |
| 209.10 | [Winding](R2D209/Winding.lean) · `lift_unique`, `transported`, `one_turn`, `two_turns`, `no_section` · [Grid](R2D209/Grid.lean) · `phase_lap`, `direction_lap` · [Exchange](R2D209/Exchange.lean) · `ordinary_history`, `return_iff`, `period` | Continuous lifts on the real parameter line, absence of a continuous section of doubling, both finite lap changes and exact first positive return times. Apply the circle result to each mark on a fixed interior orbit. |
| 209.11 | [Focus](R2D209/Focus.lean) · `zero_mark`, `advanced`, `indistinguishable`, `phase_form`, `ellipse` | Position as a square, arbitrary unit phase advances, ellipse formula and invariance of every position under common reversal. |
| 209.12 | [Focus](R2D209/Focus.lean) · `quadratic`, `clear`, `three`, `two` | Three arbitrary distinct unit offsets give an equivalence with equality of marked records. The two-offset example is proved for conjugate offsets with the stated real part. Rotation to their midpoint and choice of the two shares appear in §209.13. |

## What changes when two records are compared?

| Result | Formal declarations | Scope |
|---|---|---|
| 209.13 | [Kepler](R2D209/Kepler.lean) · `crossed`, `crossed_count` · [Alignment](R2D209/Alignment.lean) · `reverse_one`, `reverse_both` · [Exchange](R2D209/Exchange.lean) · `conserve`, `difference`, `together`, `aligned`, `detectable` | One reversal changes the crossed samples, simultaneous reversal preserves them. The exchange conserves total squared magnitude and gives the exact contrast against a retained mark. |
| 209.14 | [Alignment](R2D209/Alignment.lean) · `component_iff`, `all_alignments`, `triangle`, `presentations`, `decomposition`, `reports` | The quotient by the edge relation indexes the connected components, including isolated vertices. Equal reports differ by one freely chosen reversal per component. Both cardinalities hold for every finite vertex type. |
| 209.15 and 209.15.1 | [Fibers](R2D209/Fibers.lean) · `quotient_fiber`, `unique_rep`, `unchanged`, `free_above`, `mean`, `correction`, `fixed_case` | A bijection on each fiber over a nonfixed retained record, preservation of the mean count under free reversal and the exact fixed-point correction. The finite domains are closed under the two involutions and restriction commutes with reversal. |

## Interpretation

The algebra and counts distinguish a joint replacement from separate reuse. The completed family includes the radial return and both senses of circulation. The classification concerns connected, unbranched cyclic refinements on this same family. The physical choice of admissible comparisons and the identification of a count with gravitational support belong to the R²D interpretation. The directed perihelion reading is the mixed product in (209.20). Its invariance under a common reversal follows from the phase comparison. No orbital perturbation law enters the formal development.

[Tests.lean](Tests.lean) exercises representative conclusions. [verify.py](verify.py) rebuilds the modules, checks the regression examples and checks the complete named inventory against [Audit.lean](Audit.lean). The [recorded run](verification/run.txt) includes both independent enumerations.
