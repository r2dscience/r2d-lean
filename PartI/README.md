# R²D Part I • Foundational counting architecture

**Start with [SixPostulates.md](SixPostulates.md) and the [eight-page report](R2D-Six-Postulates.pdf).** Ten new modules establish conditions for the six realization postulates. The [joint model](R2DPartI/JointRealization.lean) supplies an existence proof. The [control models](R2DPartI/CountControls.lean) show what is left undetermined by the weaker arithmetic alone. Run the separate enumeration with `python3 verify_six.py`. The studies below record earlier stages.

**Previous study of [OccupiedExpression.md](OccupiedExpression.md) and the [six-page report](R2D-Occupied-Expression.pdf).** Eleven modules test which enclosing comparisons preserve occupied counts. They include finite examples, a sharp bound for single-place changes and an exact conditional test for P2. Run the additional check of fixed weights with `python3 verify_occupancy.py`.

[CarriedOccurrences.md](CarriedOccurrences.md) and its [six-page report](R2D-Carried-Occurrences.pdf) describe the preceding study. It uses ten Lean modules to examine a fixed word across admissible complete passages, with independent counts of possible words, realized blocks and structural slots. Run the full family check with `python3 verify_carry.py`.

The earlier study in [Comparisons.md](Comparisons.md) includes an [illustrated argument](R2D-Replacement-Comparisons.pdf). It added 126 named theorems and 11 tests.

[Principles.md](Principles.md) gives the previous reduction of the six realization postulates. Its [six-page guide](R2D-Realization-Principles.pdf) includes the worked example and minimum test count.

[Completion.md](Completion.md) describes the earlier study of complete replacement. The [illustrated guide](R2D-Complete-Replacement.pdf) shows the exact incidence table, its classification and the convergence result. That earlier release added 68 public theorems. The earlier [realization study](Realization.md) is included. For separate enumeration checks, run `python3 verify_171.py` and `python3 verify_172.py`.

A machine-checked companion to [Part I, A Theory of Dimensionless Recursive Counting](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md). The source snapshot is identified by Git blob `0b3ed1cbb37681e809f57626d60625ec7db26613`. It includes the December 13 clarifications on peer closures, recurrence and carry. This is a separate research project. It changes no canon text.

## Start here

For a mathematical reading, begin with `R2DPartI/Boundary.lean`, then `Composition.lean` and `Compatibility.lean`. For a concrete result, go straight to `Coins.lean` and search for `extension_threshold` and `slice_threshold`. For the link from finite counts to the proposed realization relations, read `Support.lean`.

Lean 4.19.0 and Mathlib v4.19.0 are pinned. With [Elan](https://lean-lang.org/install/) installed, extract the archive and open a terminal in the directory containing `lakefile.toml`. Run these commands in order.

```sh
lean --version
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.LinearCombination Mathlib.Tactic.Zify Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Data.Nat.Choose.Vandermonde Mathlib.Data.Nat.Choose.Sum Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Sigma Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Powerset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset
lake --wfail build
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The first setup requires network access for the toolchain, source packages and Mathlib cache. A full `lake exe cache get` also works. There are no compiled binaries in the archive. Tests succeed silently. The audit prints its report and ends with PASS. The included `audit.txt` records the checked run. It lists dependencies for public declarations including generated lemmas. Ordering can vary.

The project contains 878 public named theorems across 79 source modules and 88 additional tests. These include helper statements and logical refinements of the same proposition. Several declarations address different parts of one physical question. See `Theorems.md` for direct source links.

## How the proof is organized

The first input is an enclosing admission condition on candidate joint realizations. A second input classifies each admitted realization into exactly one readable macrostate. A candidate need not be admitted. A readable label can have an empty fiber. No probability, trajectory, energy, information, computation or clock is needed to define the count.

1. The type of formal microstates consists of candidates satisfying the admission relation. For heterogeneous peers the candidates are dependent tuples. The choice of a product as the unrestricted joint space encodes Axiom 5. The cardinality of that product is then a mathematical consequence.
2. A macrostate fiber consists of admitted tuples with one specified classification. Its cardinality is W. The compatible domain's cardinality is Θ. The proof partitions the latter into fibers, giving Θ = ∑ W. This sum is absent from the definition of Θ.
3. A new enclosing classification may admit only certain tuples of peer classes. The recursive construction counts the witness choices behind each admitted tuple and adds over those tuples. The product formula presumes every combination inside that particular tuple of fibers is allowed. An extra restriction inside a tuple must be counted separately.
4. Occurrences and occupied slots are indexed separately. With freely chosen finite index domains, freely repeatable realizations and no realization postulate, two histograms can be represented exactly when neither places a positive count in an empty native class. This converse is `Support.histograms_iff`. It describes the bare counting model, not a physical sampling mechanism.
5. The enclosing compatibility relation may connect a whole to several local readings. Reconstruction by summation requires each enclosing realization to belong to exactly one selected local class. `Compatibility.overlap` checks a case of double counting. Where classes are empty, the log reconstruction is over positive support only.

## Map to Appendix A.3

Names below omit the prefix `R2D.PartI.`. The scope of each theorem is the displayed Lean type, including its hypotheses.

| Part I | Main declarations | Scope |
|---|---|---|
| T1 | `Boundary.permutes_fiber`, `Boundary.relabel` | Class-preserving permutations and bijective relabeling. |
| T2 | `Boundary.unique_class`, `Boundary.disjoint_classes`, `Boundary.theta_eq_sum` | A disjoint partition yields addition. |
| T3 | `Indexed.states_distinct`, `Identity.fixed_iff_one` | Boundary ownership is encoded. A separate symmetry proof tests whether a particular realization is distinguished by classification alone. |
| T4 | `Indexed.counts_distinct`, `Indexed.equal_numbers_distinct_counts` | Different owners can have equal numerical counts. There is no assertion that underlying types have unequal cardinalities. |
| T5 | `Boundary.compatible_product`, `Composition.sum_products`, `Readings.log_composition` | Cartesian composition, weighted compatible tuples and logarithms of positive products. |
| T6 | `Readings.possibility_sub` | Possibility as an entropy difference, for positive counts. |
| T7 | `Readings.directional_identity`, `Compatibility.direction` | Cancellation of local factors in the complete directional comparison. |
| T8 | `Readings.uniform_iff`, `Readings.deltaP_pos_iff` | Zero and positive directional possibility. |
| T9 | `Compatibility.reconstruction`, `reconstruction_support`, `reconstruction_all` | Unique coverage first, logarithmic rewriting second. |
| T10 | `Boundary.Realization.native_invariant`, `Support.histograms_iff` | W belongs to the fixed classification. Possible realizations can support many count records. |
| T11 | `Readings.native_closure`, `Readings.list_closure` | Native ratios telescope along any finite return with positive visited counts. |
| T12 | `Readings.possibility_closes_iff`, `CoinBoundary.at_sixty_then_forty` | Cross-product criterion and a concrete nonclosing possibility difference. |
| T13 | `Carry.two_in_fiber`, `Carry.no_path_on_attained`, `Returns.continuation_counts` | A shared enclosing classification need not determine the peer path or continuation counts. |
| T14 | `Readings.occurrence_loss` | Nonnegative loss and equality conditions under positive oriented leg counts. |
| T15 | `Readings.imbalance_product`, `Readings.imbalance_common_domain` | The endpoint recurrence quotient requires one common comparison domain. |

### Two important qualifications

Axioms 1 and 4 motivate tagging states with their boundary. Tagging is a modeling decision. Distinct indices do not prove that two untagged sets are unequal or that no isomorphism exists. Independently, `Identity.fixed_iff_one` proves that every relabeling preserving classification fixes a particular microstate exactly when its fiber has one member. A nonsingleton class cannot select a particular member invariantly without extra structure.

In Definition 19 the denominator W counts possibilities at the local boundary. The implementation follows the displayed ratio and local-fiber example. The mean extension need not be an integer. An interpretation as a common extension count needs a map to representatives and equal fiber sizes. Both requirements appear in `Compatibility.uniform_per_representative`.

## Earlier modules on returns, realization and limits

- `Returns` covers Definitions 22–30. A readable return is a finite path with the same endpoints. Closure also requires compatibility with an enclosing occurrence. Opposed retentions cancel for a nonzero interval exactly when productive constraints agree. The nonnegative total constraint and the productive component are distinct. The path type permits length zero.
- `Carry` takes an enclosing occurrence and a family of joint peer closures as inputs. A contextualized entry reads back its occurrence. A bare peer entry determines that occurrence only when the corresponding projected families do not overlap. The path's recoverability and the survival of a relation are distinct claims.
- `Realization` uses Postulates 1–5 as local hypotheses. Proportionality has an explicit absolute log-error tolerance ε. The new Occupied module derives the occupancy equation in a finite model with additional hypotheses. `Support.occupancy_from_counts` connects that bound to actual conditional cardinalities. No conservation law or specific error tolerance is inferred from counting.
- `Realization.factor_bounds` proves a finite arithmetic inequality. Postulate 3 identifies the factor product with measured directional efficiency. Postulate 5 links loss to a background increment. The exact 5,5 example in `Support.background_example` requires both. The recurrence law is likewise a premise in `Realization.representative_invariance`.
- `Limits` formalizes coherence, a readability condition and two opposing divergences. A complete record can retain both distinctions at either divergence. The endpoint results assume a finite chain and an open terminal path. The existence of physical endpoints, the origin of causal orientation in Postulate 6 and the physical interpretation of the horizons lie outside these proofs.

## Appendix B checks

For n coins, the set of tails is a finite subset of the n positions. Its size is the macrostate. The number of such subsets is proved to be the binomial coefficient. The next layer composes landscapes by a recursive sum of products. Vandermonde's identity evaluates that composition. No enumeration of 2^100 entries is required.

With ten groups of ten, compare local counts five and six. Both enclosing fibers are positive for 6 ≤ J ≤ 95. At total J the extension ratio is (J − 5)/(96 − J). The native ratio is 5/6. Their product exceeds one exactly from J = 55 onward in this range. Extension alone favors six from J = 51. At J = 60 the full ratio is 275/216. Returning at J = 40 gives a net possibility difference of ln(154/63) while the native difference totals zero.

## Trust and reproducibility

Lean checked the exact source against Lean 4.19.0 and the Mathlib v4.19.0 snapshot at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In the build environment, Lake was pointed to local copies of the pinned dependency sources and matching precompiled Mathlib files. The distribution manifest uses the public Git URLs and exact revisions. No user data or unpublished proof source was sent to a proof service.

`Audit.lean` examines all theorem declarations in imported project modules, including private helpers and compiler-generated theorems. It rejects dependencies outside Lean's standard `propext`, `Quot.sound` and `Classical.choice`. It rejects project logical axioms. Lean's internal unsafe compiler declarations are not logical premises. No such name is accepted as a theorem dependency. The audit checks the logical dependencies of the Lean statements. Reviewing whether each statement matches the intended science remains essential.
