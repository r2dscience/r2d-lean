# Complete replacement and surviving distinctions

## Result

Completing an admitted return leaves the number of ways behind each readable distinction open. When a new description reports a fixed native count, it must carry the original multiplicity to answer all of the original counting questions exactly. A new native count is a distinct comparison.

Read [the four-page guide](R2D-Complete-Replacement.pdf) first. The following map identifies which steps Lean checked and how to test a proposed enclosure.

## 1. Identify the unit

For covered labels let p assign each original entry to one label. A distinction f survives if the label determines it. For any original weight w the unique rule answering **all** the same counting questions assigns to label y the sum of w over the entries that p sends to y. Composing two such assignments gives the same count as a single direct assignment.

Giving every supported label one unit preserves all ratios exactly when the number of original unit entries per label is constant. If only a coarser partition is readable, it suffices and is necessary for the mean number in every nonempty class to equal the overall mean. These statements handle a specified assignment. When one peer closure can represent multiple enclosing occurrences, include its occurrence context before treating the assignment as a function.

- [Inherited.lean](R2DPartI/Inherited.lean) proves composition, the mean criterion, the single-label test and a sufficient condition from reversible symmetries of the counted domain.
- [Survival.lean](R2DPartI/Survival.lean) proves the unique exact weights, the consequence of recoverability, the four-position example and the directional possibility criterion.
- [CarryExample.lean](R2DPartI/CarryExample.lean) constructs actual readable peer returns through 1, 2 or 3. Distinguish visiting 3 from visiting either other label. The allowed continuation rule depends only on that distinction. Two closed twelve-trip records each cover exactly the same six possible adjacent pairs, including the last-to-first pair. Their counts are (8,4) and (6,6). The same list of possible continuations leaves realized frequencies open.

## 2. Separate equal coverage from proportional coverage

[Divisions.lean](R2DPartI/Divisions.lean) exhausts cyclic divisions of the specified fifteen-change passage of [Addendum 171](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-171-what-counts-as-one-replacement.md#L129-L198). The passage and orientation are fixed. Cut 0 precedes the first A. Each of five successive groups must change one mark net in absolute colors. Starting at the least selected cut avoids multiple copies of one cyclic division. Lean checks the table by kernel reduction and proves membership equivalent to the five ordered cuts and five net changes.

[CutBalance.lean](R2DPartI/CutBalance.lean) uses nonnegative integer frequencies for the sixteen rows, numbered 0 through 15 as in the guide. The proof of `classification` solves the fifteen equations for counts (7k+n, 4k+n, 5k+n) repeated five times, for all natural k and n. This is a theorem about multisets of completed divisions. It places no additional requirement on order. Restricting their order might exclude some multisets.

| Comparison | Reference classes | Lean results |
|---|---|---|
| Bare cuts | 15 units, one per cut | `balance_iff`, `realize`, `total_formula`, `minimum` |
| Pairs of division and cut | 80 units, with multiplicities 7, 4, 5 repeating | `all_once`, `proportional_iff`, `two_equal_readings` |
| Every division used | Each row has positive weight | `imbalance`, `no_full_support`, `near_balance` |

For the bare cuts, equality forces rows 0, 2, 9, 12 and 14 to have zero weight. Six selections of divisions suffice to cover each cut twice. The four divisions in Addendum 171 §171.7 answer a different question. They allow all cuts to be covered at least once with the cycle distinguished. Equal coverage is a stronger requirement.

For the incidence count, proportionality is equivalent to the indicated integer scale k because counts in the ratio 5 to 4 differ by one scale unit. At scale six there are two explicit full-support examples with the same projected counts despite different frequencies of the divisions. Neither example identifies a clock, a sampling distribution or a microstate trajectory.

## 3. Test whether a realization law is forced

For positive native counts Wᵢ and Wₖ define D = Wᵢ νₖ − Wₖ νᵢ. A block contributes nonnegative occurrence counts at one fixed comparison. A cut must encode the constraints determining which blocks can follow. In particular two records can be joined at the same labeled cut only if that join is actually admissible. A local return whose enclosing conditions have changed need not be repeatable.

The new criterion is uniform. For every positive tolerance there must be a common threshold of νᵢ + νₖ beyond which **every** admitted record has both counts positive and log ratio error at most that tolerance. At least one repeatable record with positive combined count makes the large-count question nonvacuous.

- [ReturnCriterion.lean](R2DPartI/ReturnCriterion.lean) proves that any unbalanced admitted return yields unbounded discrepancy by repetition. When all cuts can reach each other, exact balance on every return is equivalent to the existence of integer values at cuts whose successive differences give the block discrepancies.
- [Convergence.lean](R2DPartI/Convergence.lean) proves necessity and gives an explicit sufficient threshold. With an absolute record discrepancy bound M, combined count above M + 2M/ε suffices for log tolerance ε.
- [FiniteCuts.lean](R2DPartI/FiniteCuts.lean) proves the full equivalence with finite cuts and bounded block discrepancies. Connectivity is unnecessary. For q cuts and absolute single-block discrepancy at most L, deleting balanced closed portions bounds record discrepancy by qL. Finite block types automatically give a bound. The theorem applies to each positive pair. For finitely many pairs take the largest of their thresholds and require every pair to meet its count threshold.

This gives a test for a proposed physical specialization. Specify the complete admissible comparison independently of observed proportions. A repeatable return with nonzero discrepancy rules out a uniform law. It need not rule out convergence for a selected record. Forcing every ratio under every enclosing restriction would imply zero directional possibility, by `Survival.extension_ratio_iff`. The earlier [occurrence and occupancy analysis](Realization.md) gives the additional premises for Postulate 2.

## Source and verification

The canonical definitions used here are [Part I §3.8.5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L1836-L1855), [Definitions 26–30](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L3896-L3986), [Axioms 4–6](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4399-L4504), [Addendum 104 §104.7](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-104-the-count-relation-survives-before-state-identity.md#L638-L776), [Addendum 120 §120.8](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.md#L508-L582) and [Addendum 172 §§172.2–4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-172-what-does-multiplication-preserve.md#L59-L132).

The two Python scripts give independent finite checks. The new [verify_172.py](verify_172.py) counts 192 fixed-order passages and tests complete families, restrictions and repetitions. Its results are separate from Lean. None of the new Lean proofs requires a Python output. The Lean enumeration of the sixteen divisions uses the five-bit absolute coloring, while the four-bit agreement patterns in [verify_171.py](verify_171.py) serve the different origin comparison of §171.3.

See [README.md](README.md) for commands and [Theorems.md](Theorems.md) for the declaration index. All builds used Lean 4.19.0 and local copies of the pinned dependencies. This research companion leaves the canon unchanged.
