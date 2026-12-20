# The six realization postulates

The [eight-page report](R2D-Six-Postulates.pdf) gives the findings. The [theorem index](Theorems.md) links to the declarations. [Part I, Appendix A.4](https://github.com/r2dscience/r2d-canon-publication/blob/e52d5df5c6f0b84921f261bf993c107a41857d2b/canon/part-i.md#L4916-L5226) supplies the physical statements.

## Scope of closure

The enclosure specifies the compatible replacements, the distinctions they express and which comparisons survive them. Reclassifying a permitted return as an occurrence leaves open how often it occurs and how many places it occupies. The [earlier study](OccupiedExpression.md) shows this even when two readings preserve the same enclosing identity at every depth.

This study proves conditional laws, precise converses in specified models and an example realizing the six mathematical requirements together. The hypotheses below are alternative ways to obtain a result. The joint construction does not require every sufficient condition in the individual studies. There is no assertion of a unique smallest set of physical premises.

## P1 and P2 · Occurrence and occupancy

[ResolvedRecords](R2DPartI/ResolvedRecords.lean) fixes positive native counts and takes resolution to mean a sufficiently large combined occurrence count. Every positive tolerance must work uniformly on all permitted records above some threshold. A record may begin at any admitted cut.

* **P1 by itself.** For finitely many cuts and blocks, [FiniteCuts.finite_iff](R2DPartI/FiniteCuts.lean) reduces this condition to native proportions on every repeatable return. Arbitrarily long records are needed for a nonvacuous interpretation.
* **P1 with a finite set of responses.** Suppose each block admits arbitrarily large continuations and at least one block is permitted. Fix a finite list of pairs of occupied log ratio and bias. Theorem `joint_iff` says that uniform P1 and the availability of an exact P2 response for every sufficiently large record hold together exactly when each block has the native ratio and the native log ratio is an allowed difference. Availability is weaker than showing that an actual occupancy measurement selects the right pair.
* **Reason.** A finite set of differences has a positive gap from every unequal candidate to the target. Hence large records are exact. Subtract the equalities for a continuation with and without its first block. Alternating blocks with counts (1,2) and (2,1) show why the restriction matters. Complete pairs balance. Long odd prefixes approach equality without reaching it.

[MatchedExtensions](R2DPartI/MatchedExtensions.lean) supplies a separate construction for actual occupied counts. The enclosure fixes simultaneous configurations, admitted extensions and their incidence. A class with T extensions, mean completion count u, L configurations and constant occupied count c satisfies Lc = Tu. Equal class means give the extension ratio. For the comparison from B to A, we identify P2 using exact P1, the admitted fraction q of each class’s extensions, T = Θq for the class and the retention calibration ΔR = ln(q_B/q_A). The formal comparison also keeps both classes occupied with a fixed total and a bounded minority.

* In `connected_law`, class-preserving exchanges connect configurations and stabilize their occupied counts. Exchanges of extensions that preserve the entire incidence table connect the extensions and equalize completion counts.
* In `universal_iff`, equal means for **every** positive profile constant on each exchange group hold exactly when each group has the global class proportions. A single profile may work by cancellation.
* In `grouped_law`, three groups each contain two A and one B. Four configurations omit groups 0, 1, 2, 0. Their completion counts are 2, 3, 3 by group, and every configuration expresses four A and two B. In `separate_failure`, all choices of five A out of six and one B out of three give 18 configurations. Both classes are separately symmetric and every extension occurs. The occupied ratio is five instead of two.

## P3 and P5 · One comparison of marked exchanges

[OpposedExchange](R2DPartI/OpposedExchange.lean) fixes positive i and k. Each peer has i heads and k tails in the central pair. The enclosure permits central pairs H and ordered opposed pairs L, with optional copy tags. For clarity H and L below denote the two counts. Mark a head of the first peer and a tail of the second, then exchange their classifications. The marked positions make the operation reversible. No trajectory of an individual constituent is required.

1. Suppose every forward exchange stays in the selected family. Then H × ik ≤ L × (i+1)(k+1). Theorem `p3_iff` identifies equality, hence P3 for η = L/H, with coverage of **every** reverse mark.
2. Suppose the background count is the minimum number of labels distinguishing the available marks within each occurrence, with reuse across occurrences. This is a proposed physical identification. The minimum is the largest number of marks in any one occurrence. By `p5_iff`, P5 holds precisely when all opposed occurrences receive this same number. Under full coverage the minima are ik and (i+1)(k+1). Theorem `joint_iff` then gives both laws and positive log growth.
3. Theorem `partial_coverage` keeps two central pairs and one opposed pair at i = k = 1. The minima are 1 and 2. P5 holds at η = 1/2, while P3 would require 1/4.

[BackgroundRoutes](R2DPartI/BackgroundRoutes.lean) tests another identification. Give each enclosing state one positive integer background count and attach a split to each directed comparison. Each step multiplies the count by (i+1)(k+1)/(ik). In a finite family reachable from one origin, `existence_iff` proves that such counts exist precisely when all routes from that origin to each state give the same product. Multiply the reference route ratios by a common denominator. All solutions agree up to a common scale. By `finite_test` it suffices to check the chosen reference routes against each edge. The test is finite when the set of comparisons is finite.

The direct split (1,1) takes 4 to 16. The splits (2,2) and (3,3) take 4 to 9 to 16. Two (1,1) steps take 4 to 64 and cannot end in the same fully specified state as the direct comparison. At equal total the factor determines the unordered split by `same_total`. At different totals, (1,8) and (2,2) both give 9/4.

## P4 · Recurrence weighting

[RecurrenceClosure](R2DPartI/RecurrenceClosure.lean) gives an exact test for pairwise comparisons of additive readings on the same entries. In `positive_iff` and `universal_iff`, equality of the sums on the specified pairs forces equality of the two totals for all readings precisely when every assignment of −1, 0 and 1 with opposite marks on every specified pair has total zero. This remains true for strictly positive readings.

Two exhaustive partitions of the entries group them by peer closure and enclosing occurrence. Each group in a partition must carry the calibrated representative value for that partition. Regrouping the equal totals then gives the weighted law in `from_pairs`. The readings (2,2,2) and (1,3,1) agree on adjacent pairs yet have totals six and five. A common domain alone is insufficient.

[LegConsistency](R2DPartI/LegConsistency.lean) checks a potential error across P1–P4. Fixed state log differences telescope to zero around a return. The efficiency η concerns counts of completed opposed legs. Adding the extra equation ΣΔτ = ln η would contradict exact state balance at η < 1. With errors bounded by ε per comparison, that extra equation requires −ln η ≤ Σε. Theorem `fit_iff` gives the complete test in real log coordinates, including P4. It does not assert realizability of arbitrary real coordinates by integer counts. The joint construction keeps the two domains distinct, in keeping with Part I §3.6.5.

## P6 · Endpoints, terminal openness and direction

[TerminalPath](R2DPartI/TerminalPath.lean) distinguishes three assumptions.

* For a common reduced efficiency s/r with 1 < s < r, consecutive comparisons share one integer background at each join. In `exact_span`, n steps with given endpoints are possible exactly for endpoints sⁿt and rⁿt with t a positive integer. For 25/36 the endpoints 625 and 1,296 admit two steps through 900.
* If the same comparisons join successive levels of a nonempty interval of integer indices, `levels` gives attained lower and upper bounds. Identifying joins across levels is extra structure. Alternating efficiencies 4/9 and 9/16 permit the unbounded sequence 4, 9, 16, 36, 64, … . Finite local counts do not select the limits or identify the physical primitive recurrence.
* On a nonempty path of strict losses, a shared background grows. If equal endpoint labels imply equal background counts then the path is open. Theorem `hidden_return` permits A, B, A with counts 1, 4, 16 when labels omit that distinction.

[OrientationSource](R2DPartI/OrientationSource.lean) assigns each directed link the action of preserving or reversing a sign. Given reachability from the terminal comparison, consistent reversal parity along routes is necessary and sufficient for propagation of its supplied sign. In `reversal_forced`, reversing the terminal sign reverses the resulting signs. Solving link equations in either direction may give a unique assignment without directed reachability, as `unique_without_forward` shows. The existence of a direction and its physical causal priority require an interpretation beyond those equations.

## Joint construction and controls

[JointRealization.simultaneous](R2DPartI/JointRealization.lean) admits arbitrary positive i, k, d, n, r and a nonempty finite type of copies of the marked pair family. The state comparison uses n occurrences per alternative. Each alternative admits the first k places in each column. The first context changes column counts k to k+1 and available heights k to k+1. The second changes columns d to d+1 and heights k+1 to k. These are counts of places per configuration. The model uses signed local intervals +1 and −1, upper interval 1, equal recurrence counts r, and an ordered upper occurrence that specifies the allowed local returns. Two levels and that action are supplied by the construction.

For i = 2, k = 3, d = 4, n = 1 and one pair copy, occupied counts are 27, 24, 45. The state ratios 2/3 and 3/2 cancel in the product. The completed leg counts 100 and 50 give η = 1/2. The productive and background terms in P4 are ln(4/3) and ln(5/4). Their sum ln(5/3) differs from the P5 increment ln(12/6) = ln 2. Theorem `same_increment_iff` proves equality of the **net P4 reading** and P5 increment exactly for d = i in this family. Equating the P4 background term to the P5 increment would be another assumption.

[CountControls.independent](R2DPartI/CountControls.lean) constructs all 64 truth patterns for five quantitative tests and terminal openness in a weaker two-level model. It permits separate choices of state counts, occupied places, completed leg counts, recurrence, background growth and endpoint labels. It omits full reverse coverage, the minimum rule and the requirement that a state label determine the background. The result establishes independence in this model only. It gives no independence result for the whole canon or a physical test of causal priority.

## Reproduction

Run `python3 verify.py` in the configured archive root. See the [setup instructions](../README.md) for a new installation. The [tests](Tests.lean) include 18 new examples. The [independent enumeration](verify_six.py) uses exact arithmetic to check the 64 patterns, forward-closed marked families for positive splits of total at most three, pair comparisons on up to five entries, and 4,096 parameter combinations. Lean proves the general statements, subject to their stated hypotheses.
