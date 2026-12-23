# What the enclosing count determines

**Proof guide for R²D Addendum 189** · Josh E. Baker · December 23, 2026

The unit throughout a nested comparison is one element of a finite, nonempty domain. A reading is a function on that domain. Equal outputs constitute a class. No frequencies of physical occurrences are assumed. [Part I, definitions 7–12](https://github.com/r2dscience/r2d-canon-publication/blob/01e78df02b0f23eeccb2ece4312d6a25c027425d/canon/part-i.md#L3560-L3642) defines the entropy of one class by its logarithmic multiplicity. The entropy of a reading is the log size of the whole domain less the mean log size of the class containing each realization.

## Theorem 189.1

If every equality of X readings implies equality of Y readings, call the two readings nested. In the metric setting below, their squared distance is the loss of reading entropy. It is also the logarithm of the ratio of the counts of Y-preserving and X-preserving substitution tables, divided by the number of initial units.

| Result | Lean source |
| --- | --- |
| Class sizes, uniform average and reading entropy | [Counts](R2D189/Counts.lean) |
| One independent representative in the same class per row. Table products, logarithms and strict loss | [Tables](R2D189/Tables.lean) |
| Means, centered second moments and mean absolute deviation on Cartesian powers | [Average](R2D189/Average.lean) |
| Upper bound on conditional entropy by the mean log of the conditional support bound | [Support](R2D189/Support.lean) |
| Integer interval bijection, equal label counts and two bounds on the numbers of intersecting intervals | [Coupling](R2D189/Coupling.lean) |
| Application inside every class of an arbitrary reading | [Label](R2D189/Label.lean) |
| Bounds on both conditional entropies for the coupled readings | [LabelCost](R2D189/LabelCost.lean) |
| Product fibres and an integer alphabet within a factor of two of the geometric mean | [Replication](R2D189/Replication.lean) |
| Normalized comparison and vanishing error | [Limit](R2D189/Limit.lean) |
| Exact distance, table ratio, recovery criterion and three-reading identity | [Geometry](R2D189/Geometry.lean#L125-L151) |
| Agreement with the shared-test construction on all nested comparisons | [Agreement](R2D189/Agreement.lean) |

### The four metric hypotheses

[Geometry](R2D189/Geometry.lean#L27-L55) assigns points in a pseudometric space. The projection inequality is one-sided. Equality for a general nested pair is the conclusion.

1. **projection** bounds the squared distance from a finer reading to a coarser one by the entropy difference.
2. **uniform** gives equality when the finer reading distinguishes every original unit and both readings ignore the same fresh coordinate.
3. **replicate** multiplies squared distance by the number of independent copies.
4. **adjoin** adds the log size of an independent, uniform label when that label accompanies only the fine reading. The hypothesis tests independence by counting occurrences of every label inside every fine class.

The proof builds a balanced label inside each product class. Its size is the rounded-up geometric mean of the class sizes, with each class weighted by its number of realizations. The two conditional entropy costs grow at most on the order of the square root of the number of copies. The distance error divided by the square root of the number of copies therefore tends to zero. The limiting identity follows in [nested_distance](R2D189/Geometry.lean#L125). Neither the final equality nor the existence of the balanced label is a hypothesis.

[Witness](R2D189/Witness.lean) supplies a model of these four requirements. It assigns a reading its scalar entropy and uses the square root of the absolute difference as distance. This verifies consistency and illustrates how weak the requirements are away from nested readings. It identifies partitions of equal entropy. The common test vectors in [Hilbert](R2D189/Hilbert.lean#L21) distinguish different partitions.

### The connection to the adelic cone

This paragraph gives the written application of the Lean implication. It uses the [readable Lean edition](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) at revision 6b1a33c. That project is independent of this Lean build. The correspondence below has not itself been implemented as a Lean instance importing that project.

Represent a finite domain by a uniform block of sites. The comparisons here depend only on finitely many sites. A relabeling that preserves the fibres leaves the point unchanged. A common permutation of outcomes acts by an isometry. Distinct presentations of the same finite comparison can be placed on a common product of blocks and matched by a permutation within corresponding classes. See [Info, lines 67–136](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L67-L136).

The [squared-radius theorem](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Entropy.lean#L270-L293) translates the [projection estimate](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L137-L151) into the first requirement. The [pairing with the full uniform record](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Entropy.lean#L35-L47) gives the second by expanding the squared distance. The proof thus uses the source's radius theorem. Setting the coarse reading constant recovers that formula as a consistency check.

For independent pairs (U,V) and (S,T), the source's independent sum rule and its [pairing law](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/EntropyCone.lean#L259-L265) give

$$
D((U,S),(V,T))^2=D(U,V)^2+D(S,T)^2.
$$

Iteration gives the third requirement. For the fourth, take the second pair to be a uniform label and a constant. The balanced counts give a bijection, within each fine class, from slots with each label to slots with the corresponding fresh coordinate. This preserves the coarse reading too. Thus an independent label can replace the fresh coordinate by a local permutation. No subtraction of cone points or cancellation law for cone addition is used.

## Theorem 189.2

[Probes](R2D189/Probes.lean) constructs the common tests, counts the accepted lists and sums the logarithmic series. [Calibration](R2D189/Calibration.lean#L124) derives the level weights from a nonnegative series finite on all positive proportions up to one, additivity on independent products and the half-unit normalization. These are requirements on a comparison.

[Vectors](R2D189/Vectors.lean) constructs genuine sequence-space elements and proves the radius and nested difference identities for all finite real exponents at least one. The weighted comparison measure is absorbed into the coordinates by taking the appropriate root. [Independent](R2D189/Independent.lean) and [Hilbert](R2D189/Hilbert.lean#L71) compute the actual inner product of the two binary coordinate readings. It is log(4/3), which is strictly positive. The [source model](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/EntropyCone.lean#L94-L142) requires zero for this pair.

## Theorem 189.3

[Signs](R2D189/Signs.lean#L214) proves both directions of the real-valued score law. Evenness and preservation of the mean on all complete binary trees characterize the quadratic score. The two-sign example distinguishes the mean square from the entropy of the retained sum. The final theorem identifies the exponent when a power score and a squared distance both double.

## Theorem 189.4

[Digits](R2D189/Digits.lean) counts common and joint prefixes, reindexes the weighted sum by shared positions, proves uniqueness of the normalized nonnegative logarithmic interval weight and derives the step-profile pairing. The final theorem [period_limit](R2D189/Digits.lean#L460) passes to the integral for two supplied sequences of common step approximations converging in L² for every digit. The interval measure is Lebesgue measure in log coordinates transported by the exponential.

Existence of those approximations is a standard analytic input outside this formalization. In log coordinates a period is a finite interval. Interval step functions are dense in its L² space. A finite list of approximations admits a common subdivision at each stage. Taking interval averages of the original profiles preserves nonnegativity and digit order. These averages converge along successively refined meshes by approximation by continuous functions and contraction of averaging in L². See the source [profiles](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/DigitProfile/Basic.lean#L6-L23) and [Gram law](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Laws.lean#L187-L198).

## Scope of the checks

[Tests](Tests.lean) includes the change of unit in §189.1. [Independent Python checks](checks.py) enumerate all partitions of up to seven labeled units once up to renaming, their nested pairs, and selected integer examples. The checks are supplementary. The proof of the limiting equality is in Lean.

[Theorem index](Index.md) · [Reproduction instructions](README.md#reproduce) · [Audit](audit.txt)
