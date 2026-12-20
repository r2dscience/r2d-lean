# Occurrence and occupancy under recursive replacement

**Result.** In Part I, changing the count boundary specifies which subordinate distinctions survive and what a completed replacement can count as. These rules permit several realized records. To derive a particular ratio, the enclosing relation must constrain the records sufficiently to force it.

This note uses [Part I, Axioms 4–6](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4399-L4497), [Postulates 1 and 2](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4918-L4995) and [Addendum 171, §171.3](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-171-what-counts-as-one-replacement.md#L79-L98). Every log comparison below assumes positive counts.

## 1. A change of comparison can resolve the occurrence question

Fix a nonzero agreement pattern q in Addendum 171. Count an admitted passage together with a pattern it visits, excluding the repeated endpoint. Classify this pair by its pattern. There are 4,320 possible incidences with 0 and 4,032 with q. The predicted occurrence ratio is therefore 14/15.

At a fixed starting cut, each of the 4,032 passages that visit q contributes one occurrence each of 0 and q. Each of the remaining 288 contributes one occurrence of 0 and none of q. Suppose any complete passage can be repeated. Both records below use the same boundary, length, compatibility rule and full set of passages.

| Realized record | Copies of each passage visiting q | Copies of each passage missing q | Visits to 0 | Visits to q | Ratio |
|---|---:|---:|---:|---:|---:|
| A | 2 | 2 | 8,640 | 8,064 | 14/15 |
| B | 1 | 16 | 8,640 | 4,032 | 7/15 |

Repeating B preserves its log error of ln 2. Size and coverage alone cannot define “sufficiently resolved” for Postulate 1. A particular realization relation might exclude B, in which case the reason for that exclusion matters.

**A constructive derivation.** Read each completed passage at all 15 starting cuts, recentering the agreement pattern to 0 each time. If z is the missing pattern, starting at x makes the missing pattern z XOR x. Every nonzero pattern is missed once. Across these readings each passage contributes 15 visits to 0 and 14 to q. Any mixture of complete passages now gives the predicted ratio exactly. This is an identity for the specified comparison. A fixed-origin physical record needs independent justification for using that comparison or an equivalent balance condition.

The included [Python enumeration](verify_171.py) checks the 4,320 passages, every nonzero pattern and the recentering property. [RealizationExamples.lean](R2DPartI/RealizationExamples.lean) takes the enumeration as input and checks the two ratios, repetition, log error and the arithmetic of equal omission counts. The Python enumeration is separate from the Lean proof.

## 2. A general test for complete replacements

For each admitted block b let dᵢ(b) and dₖ(b) count occurrences of the local classes under comparison. The imbalance is

$$D(b)=W_i d_k(b)-W_k d_i(b).$$

It adds over concatenation. If blocks compose freely, exact balance for every record holds precisely when each block balances. A biased repeatable block with both counts positive keeps its ratio through arbitrarily many repetitions.

A more interesting enclosure can restrict continuations. Suppose every allowed step from readable cut a to cut b has imbalance equal to the change in an independently constructed cut value φ. Intermediate contributions then cancel. Every return to the starting cut has zero imbalance. For an open record with all cut values between L and U, the absolute imbalance is at most U − L. In particular,

$$\left|\ln\frac{\nu_k}{\nu_i}-\ln\frac{W_k}{W_i}\right|
\le \frac{U-L}{\min(W_i\nu_k,W_k\nu_i)}.$$

This gives a numerical resolution criterion without introducing a probability distribution, clock or persistent microstate trajectory. A constant bound has predictive value when it holds across records of increasing size. The cut value must come from the allowed replacements. Defining it by accumulating the observed imbalance along a single record gives no such guarantee.

See [ReplacementBalance.lean](R2DPartI/ReplacementBalance.lean), especially `free_iff`, `balance_on_return`, `bounded_gap` and `proportional_of_gap`.

## 3. Equal occurrence records can express different configurations

Let local classes i and k have one native possibility each. One enclosing extension reads as i and two as k. Thus Kᵢ = 1, Kₖ = 2. With zero productive retention the predicted occupancy ratio is twice the occurrence ratio.

For a stronger test than choosing two unrelated histograms, let one record contain two configurations of twelve positions. The same enclosing rule permits all such pairs with all three extensions present. The occurrence domain includes both configurations. Occupancy reads the marked configuration alone. A triple lists the number in each extension in the order (i, k₁, k₂). The subscripts distinguish enclosing extensions of k.

| Record | Other configuration | Marked configuration | Occurrences (i, k) | Occupancy (i, k) | P1 exact | P2 exact |
|---|---|---|---|---|---|---|
| A | (8, 2, 2) | (4, 4, 4) | (12, 12) | (4, 8) | Yes | Yes |
| B | (6, 3, 3) | (6, 3, 3) | (12, 12) | (6, 6) | Yes | No |
| C | (10, 1, 1) | (6, 3, 3) | (16, 8) | (6, 6) | No | Yes |

A and B even agree on aggregate counts of the three enclosing extensions. C violates P1 for every log tolerance below ln 2. These are possible count records under the specified common rule. They make no claim about which physical configurations occur. The example shows why an additional restriction on the configuration matters. See the last five theorems of [RealizationExamples.lean](R2DPartI/RealizationExamples.lean).

## 4. A conditional derivation of the occupancy law

Postulate 2 asks for an exact equality. There is a way to test whether a single realization principle can supply most of it.

1. Identify a classification of enclosing occurrences by their local reading. Require that their realized ratio equals the occupied ratio. A class-by-class bijection from occupied slots to those occurrences suffices. This is stronger than the statement that a compatible peer closure can represent an enclosing occurrence.
2. Establish the log ratio of the corresponding enclosing possibilities. At zero retention, Part I Theorem 7 gives ΔS + ΔP. With productive constraint, justify independently why the effective log ratio is ΔS + ΔP − ΔR. Count the constraint once.
3. Apply the occurrence principle in both comparison domains. Let their signed log discrepancies be eₙ and eₙ₊₁. Under the preceding identifications,

$$e_n=\Delta\tau-\Delta S,\qquad e_{n+1}=\Delta G-(\Delta S+\Delta P-\Delta R).$$

Subtracting gives

$$\Delta G-(\Delta\tau+\Delta A)=e_{n+1}-e_n.$$

The signed discrepancies must agree for P2 to hold exactly. Exact proportionality in both domains suffices. If the errors are bounded separately by ε and δ, the occupancy error is at most ε + δ. Equal tolerances alone do not imply equal signed errors.

See [Adjacent.lean](R2DPartI/Adjacent.lean) for the projection, the count assumption and the error identity. These conditional results make it possible to test a proposed physical mapping. An independent measurement or derivation of retention is essential. Inferring ΔR from the observed occupancy would make this test circular.

## Scope of verification

This earlier study used the original twelve Part I modules and three additional modules. The current archive adds eight more for the [completion study](Completion.md). The [theorem index](Theorems.md) lists every public theorem. [README.md](README.md) gives reproducible Lean commands. Running `python3 verify_171.py` checks the passage enumeration separately. No canon files were changed.
