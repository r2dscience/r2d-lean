# What Counts as One Event?

**Addendum 197 · Guide to the Lean proofs**  
Josh E. Baker · 23 December 2026 · Published proof companion

[Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-197-what-counts-as-one-event.html) · [Manuscript](text/addendum-197-what-counts-as-one-event.md) · [Theorem index](Index.md) · [Build record](Verification.txt) · [Audit](audit.txt)

All names below are relative to the R2D197 namespace. The index links to the declaration of each public theorem. The six numbered theorems are the principal results. The public count also includes proofs used to establish them, special cases and worked examples.

## Reading a correspondence

**Theorem 197.1.** In [Identification](R2D197/Identification.lean), `recoverable_iff` says exactly when an answer is a function of the retained record on its range. A record that never occurs can have no answer. In [Reference](R2D197/Reference.lean), `grouping_iff` applies this to equality of assigned occurrences for all pairs of marks. The common type of occurrence names in Lean is a convenience. Only equality within each individual assignment enters the test. Assigning sources to marks is an input.

**Proposition 197.1.** The result `all_tests_descend` gives the preservation criterion for a family of tests. The lemmas `successive_iff` and `one_reference_iff` establish the equivalence of successive comparisons and all earlier–later pairs using transitivity at a single reference. The existential choice is outside the entire comparison.

## The two lists and the sharp bounds

**Theorem 197.2.** [Matching](R2D197/Matching.lean) fixes the first list and codes the second by its labels in increasing order. Thus the order acb assigns the centered marks −1, 1, 0 to A, B, C. The checks `Matching.inventory` and `Matching.marks_recognize` cover the six codes. The equality `Matching.centered_count` and equivalence `Matching.reduce_counts` identify the strict orders of actual positive extension counts with those of the contrasts.

For every matching and proposed ranking, `Matching.small_witness` constructs contrasts in {−1, 0, 1} whenever the middle constraint permits it. The unrestricted necessity argument in `Matching.permitted_iff` quantifies over integer settings. The theorem `Matching.two_or_six` counts the resulting list, which contains no duplicate codes. Ties contribute no strict ranking.

**Theorem 197.3.** [Common](R2D197/Common.lean) gives `Matching.probe_works` for all baselines at least four. The obstruction `Matching.forced_tie` excludes a strict paired CAB test at every smaller baseline. The full equivalence is `Matching.joint_iff`. The six settings are distinct and realize each order of II once. The theorem requires strictness in I at the same settings. It places no requirement on every possible matching simultaneously.

The checks `Matching.common_counts`, `Matching.same_pair_counts` and `Matching.intersection_sizes` distinguish the three–three splits from the counts of ABC. In [Retention](R2D197/Retention.lean), `Matching.pair_counts_insufficient` proves there is no function of the three pair totals that recovers the count of ABC for every matching.

**Lemma in Section 197.7.** [Rank](R2D197/Rank.lean) proves `join_strict`, `midpoint_between` and `no_forward_cancellation` under transitivity, asymmetry and stability on both sides of a common addition. The concrete computations in `Matching.nonlinear_reversal` exhibit a test that respects equality of profiles while reversing a strict comparison after a common addition. The counting interpretation of ordered pairs is given in the text.

## When a positive weighting exists

**Proposition 197.2.** The proofs `all_scores_equal_iff` and `all_positive_scores_iff` use a list containing every coordinate once. The weights range over all strictly positive integer settings. Increasing a single weight separates profiles or detects a failed component inequality.

**Theorem 197.4.** [Alternative](R2D197/Alternative.lean) proves `Alternative.gordan` directly by eliminating one column of an integer matrix at a time. A nonempty list of row indices represents nonnegative integer multiplicities with positive total. An opposite-sign pair in a column expands into repetitions of its two original rows. Consequently every cancellation in the smaller system lifts to the larger system.

For the reverse step, write the remaining scores as cᵢ and the eliminated entries as aᵢ. If some aᵢ is positive, choose p minimizing cᵢ/aᵢ over those indices. With m equal to one plus the sum of the absolute values of the aᵢ, multiply the other weights by m aₚ and take the missing weight to be 1 − m cₚ. Each positive mixed determinant is an integer at least one. This proves the strict inequalities even for the negative entries. If all entries are nonpositive, a sufficiently negative missing weight works. The construction also covers empty systems.

[Positive](R2D197/Positive.lean) adjoins the coordinate unit rows in `Alternative.positive_gordan`. Theorems `Alternative.ranking_iff` and `Alternative.balanced_ranking_iff` return to natural count profiles. They apply to any finite family of requested pairs, including adjacent pairs of an order. The latter theorem uses equal row totals to turn a nonpositive obstruction into equality in every component.

**Corollary 197.1.** In [Representation](R2D197/Representation.lean), `strict_bundle` carries a list of comparisons through repeated addition. The theorem `finite_representation` supplies one positive weighting for a finite family, provided the relation is stable on all bundles and respects componentwise dominance. A larger family may require different weights.

## Counting all the rankings

**Theorem 197.5.** In [Sweep](R2D197/Sweep.lean), a strict order is represented by the finite set of all ordered pairs it contains. The labels form a finite type with at least two elements. The first coordinates are distinct rationals. The second coordinates may repeat. Theorems `Sweep.card_profiles` and `Sweep.mem_profiles_iff` count the sign patterns and realize every allowed cut with integer coefficients. Theorems `Sweep.mem_rankings_iff` and `Sweep.count_strict_orders` count the actual relations, including coincident pair slopes only once.

[Extensions](R2D197/Extensions.lean) connects the score theorem to the original products of counts. Theorems `Extensions.baseline`, `Extensions.orders_eq_scores` and `Extensions.count_extension_orders` allow a sufficiently large positive baseline for each setting. The polynomial identity holds for arbitrary integer marks. In the counting application each mark lies between zero and the complement total. The four-mark histogram is an exact enumeration in the Python companion.

**Theorem 197.6.** In [Splicing](R2D197/Splicing.lean), `Splicing.reconstruct_eq_iff` applies to a retained state preserved by appending the same letter to equal states. It includes the observed stopping states. The results `Splicing.completed_recovery` and `Splicing.permutation_recovery` specialize this to the completed set. The example proves equality of observed edges, states and pair counts, disjointness of the two families and exact recovery of their union in `Splicing.Four.both_reconstruct`.

## Reading a clock

**Proposition 197.3.** [Clock](R2D197/Clock.lean) proves `Clock.positive_weights_iff` and `Clock.adjacent_iff` for real readings. The proof of `Clock.exactly_two` assumes a positive common tie ratio, distinct minus readings and at least two labels. Both opposite rankings are attained. The exponential change of variable and physical normalization are discussed in the manuscript.

**Proposition 197.4.** [Planar](R2D197/Planar.lean) proves `Planar.strictOrders_eq_diskOrders` using the density of rational coefficient pairs and positive rescaling into any open disk of positive radius. The direct result `Extensions.orders_eq_disk` identifies the same order set from positive extensions. The physical assumptions in (197.23) enter before this result is applied. The theorem concerns strict inequalities. It excludes ties and assigns no physical probabilities.

**Corollary 197.2.** The results `Matching.same_support`, `Matching.class_sizes` and `Matching.support_classes` distinguish two equivalence classes containing two and four matchings. Theorem `Matching.all_orders_insufficient` rules out a decoder from the set of orders alone. The result `Matching.second_alone` identifies the exact matching by the order at the known second setting. The theorem `Matching.second_recovers` constructs recovery from its count triple.

## Independent checks

[Tests.lean](Tests.lean) exercises small baselines, ties, cancellation with repetitions, empty systems, disjoint histories and the two geometric comparisons. [checks.py](checks.py) uses exact integers and fractions, including direct enumeration of the finite ranges reported in [checks.txt](checks.txt). The general proofs make no appeal to these searches.

© 2026 Josh E. Baker. All rights reserved.
