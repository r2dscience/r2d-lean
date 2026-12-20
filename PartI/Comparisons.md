# What recursive replacement determines

Read [R2D-Replacement-Comparisons.pdf](R2D-Replacement-Comparisons.pdf) for the six-page argument. [Principles.md](Principles.md) gives the earlier conditional derivations of P1–P6. [Theorems.md](Theorems.md) links each named theorem to its source line and records the logical axioms it uses. The physical hypotheses appear in the Lean statements and definitions.

**Result.** Given the original readable distinctions and counts of permitted continuations, recursive comparison forces a unique coarsest stable classification in the finite model. Even an exhaustive closed comparison can admit different realized occurrence ratios. This separates the classification that must survive from the physical specification of what counts as one realized instance.

## 1. The comparison the enclosure supplies

A cut is a point at which the enclosure specifies admissible continuations. It may include all the context needed to decide which continuations are allowed. Write Mₐ(x,y) for the number of continuations of kind a from cut x to cut y. The enclosure supplies these counts and an initial classification. Each refinement separates two cuts if their counts into some current class differ for some a.

- [StableReading.lean](R2DPartI/StableReading.lean) proves stabilization, stability of the result, and its universal property in `stops`, `stable_final`, `coarsest`, `unique` and `mandatory`. Each strict step removes at least one ordered pair, giving an upper bound of n² steps for n cuts. All finite continuations preserve agreement on the final classes for terminal tests that respect those classes (`all_depths`).
- [ContinuationCounts.lean](R2DPartI/ContinuationCounts.lean) identifies what a stronger requirement adds. Agreement for every test of a given label is equivalent to agreement of totals for each label (`through_label`). A ratio i:k for **every** terminal weighting and every positive length is equivalent to k Mₐ(x,z) = i Mₐ(y,z) for every a,z (`all_lengths`). Testing positive weights alone suffices, by comparing an all-one baseline with a single increment (`positive_only`, `complete_iff`). Requiring all these ratios puts a substantive constraint on the first comparison.
- [OneComparison.lean](R2DPartI/OneComparison.lean) uses the same sixteen exchange contexts twice. If the two possible next sources are tested separately, `forced` recovers exactly the two source classes. If only their sum is readable, `undistinguished` proves one label suffices at every depth. The choice of allowed comparisons matters even with identical alternatives.

## 2. An exhaustive comparison that leaves P1 undecided

The native classes A and B have two and four alternatives. Each directed exchange contains a direction and a pair of native alternatives. Only the class carries to the next exchange. These are enclosing contexts, with no microstate trajectory. See [Part I, §§3.3.2–3.4](https://github.com/r2dscience/r2d-canon-publication/blob/e52d5df5c6f0b84921f261bf993c107a41857d2b/canon/part-i.md#L668-L854).

[Alternating.lean](R2DPartI/Alternating.lean) proves that a closed alternating record has equal source visits. Its explicit tour uses every directed exchange exactly once. Counting each source once gives eight visits per class. Repetition preserves this discrepancy from the native ratio and defeats the uniform convergence claim in this model.

[OneComparison.lean](R2DPartI/OneComparison.lean) assigns each actual occurrence to the native alternative at the source of its exchange. Registrations can repeat without further structural change. The two assignments below use the same ordered exchange list, all the same continuation counts and the same total number of occurrences.

| Registrations per exchange from A and B | A | B | Total | Absolute log error |
|---|---:|---:|---:|---:|
| 3 and 3 | 24 | 24 | 48 | ln 2 |
| 2 and 4 | 16 | 32 | 48 | 0 |

Theorems `classifies`, `same_total`, `opposed_errors` and `not_determined` establish the distinction for arbitrarily many repetitions. A predicate of the exchange list and total count alone cannot decide exact P1 throughout this family. If the enclosure also specifies each occurrence assignment, that extra structure distinguishes the cases. This example tests sufficiency of the common data. It leaves the validity of P1 for a physically specified assignment open.

## 3. Two ways to derive P1 and P2 conditionally

**Numerical route.** In [CountRules.lean](R2DPartI/CountRules.lean) a normalized contribution F depends only on the number d of admitted extensions. Assume monotone natural values, F(0) = 0, F(1) = 1, F(2) ≤ 2, and F(mn) = F(m)F(n) for independent products. Theorems `classification` and `split_iff` leave exactly F(d) = 1 for all d > 0 or F(d) = d throughout. Either rule satisfies every condition. One determination at any d > 1 selects between them. The examples `square` and `cap` test the effect of dropping particular conditions.

[RuleConsequences.lean](R2DPartI/RuleConsequences.lean) adds contributions over disjoint alternatives. With positive support for every native alternative and common positive repeat factors within each reading, a strict difference in the two normalized responses at one d > 1 selects the respective rules. If the productive log contrast is nonzero, `identification` gives the converse for simultaneous exact P1 and P2. Zero contrast cannot distinguish the rules by these ratios.

**Classification route.** [JointReading.lean](R2DPartI/JointReading.lean) assumes that fixing one coordinate recovers the other coordinate’s classification and that all permutations of the joint alternatives preserve agreement of the labels. A swap of two joint alternatives then transfers agreement or disagreement across coordinates (`transfer`). Separate relabelings of the two factors are weaker (`separate_insufficient`). A pair of distinct extensions that represents one occurrence and two occupied positions selects which reading merges and which separates. This comparison must be identified independently.

[TwoReadings.lean](R2DPartI/TwoReadings.lean) proves `both_laws` under this joint condition, positive support and common scale factors, with a counted coordinate restriction. Both routes yield ν = rW and c = sWKq. Here W is the native count, K the mean number of possible extensions and q the fraction admitted. Restoring d independent positions of b choices each gives ΔR = (dₖ − dᵢ) ln b. The scale factors cancel in the respective ratios.

**A check on P2.** [SlotChoice.lean](R2DPartI/SlotChoice.lean) holds exact P1 and the two lists of occurrences and extensions fixed. All their entries remain represented when a single allowed pairing is removed. The two occupancy counts change from 8 and 12 to 8 and 11, and P2 fails in the second case (`different_p2`). Under the stated balance and calibration hypotheses, P2 requires equal selected fractions of available pairs (`p2_iff_equal_fraction`). With positive support, all choices covering both lists force P2 precisely when each alternative has a singleton on at least one side (`universal_p2_iff`).

## 4. What the remaining comparisons supply

| Postulate | Lean result | Additional determination |
|---|---|---|
| P3 | [PairedChoice.lean](R2DPartI/PairedChoice.lean) proves `classification` for nonempty selections of whole adjacent opposed classes. Either ordered class gives P3. Their union is invariant under exchanging peers and doubles the ratio. At i = k = 1 the ratios are 1/4 and 1/2. | Identify the class selected by a directional leg. |
| P4 | [ComparisonGraph.lean](R2DPartI/ComparisonGraph.lean) proves `fits_iff` for signed real contributions along actual links. Prescribed totals can be fitted precisely when the two sums agree in every connected component. For a connected comparison with uniform totals per unit, fitting is equivalent to P4 (`connected_uniform_iff_p4`). | Calibrate contributions independently. Requiring nonnegative contributions changes the problem. |
| P5 | [BackgroundChoice.lean](R2DPartI/BackgroundChoice.lean) proves that the fewest extra labels needed for joint distinguishability equal the largest local class size. With sizes 1, 1, 2, 4 versus 8, P3 holds and the minimum background ratio is 2 where P5 requires 4. Equal packing is the exact criterion in this model (`law_iff`). A coarsest unrestricted complement exists only for a constant or injective local reading (`coarsest_iff`). | Identify which background classification accompanies each leg. |
| P6 | [OrientationTest.lean](R2DPartI/OrientationTest.lean) proves that a reversal preserving initial readings and matched continuation counts stays indistinguishable at every refinement. An open path and its reversal have opposite imbalance (`no_orientation`). A different total for one allowed test already distinguishes them (`visible`). | Supply a direction-sensitive comparison and establish the scope of the hierarchy. Causal priority of the enclosure is retained as in Part I, Axiom 6. |

## 5. Consequence for the research program

The first useful physical comparison fixes one native alternative and distinguishes two compatible extensions. Establish whether changing between them preserves the occurrence and changes the occupied position. Establish separately which joint exchanges preserve the classifications. Under the stated structural hypotheses one such pair is enough. The earlier minimum of n − 1 scalar tests in [Principles.md](Principles.md) concerns unrestricted positive repetition profiles, a different model.

The finite examples bound what follows from the stated input data. They do not assert independence from every possible stronger definition of replacement or a globally minimal axiom system. All counts and classifications are specified without taking information, computation or a path of individual microstates as primitive.
