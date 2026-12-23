# What counts as one unit?

**R²D and geometric shrinking · Research note for Addendum 187**  
Josh E. Baker · December 22, 2026

**Specify the unit first.** A parent of period $n$ admits four attachments of denominator five. Each gives a child of period $5n$. All the ways of realizing that period constitute **One** for the period comparison. When the enclosing comparison carries the period forward, it counts them as **one**. Retain the attachment instead and different turns can count separately.

A complete attachment record selects one nested whole. It remains a separate mathematical question how many individual complex parameters belong to that whole. The formalization locates exactly where the answer requires geometry.

## One record, three counts

Fix every period and every attachment except one with denominator five. The admissible turns are $1/5$, $2/5$, $-1/5$ and $-2/5$. Each admits the same later relative turns. Hold all those later turns fixed.

| Count one unit for each | Result before the diameter estimate | Result with shrinking |
| --- | --- | --- |
| Distinct period list | 1 | 1 |
| Complete attachment history | 4 | 4 |
| Connected component compatible with the record in the fixed-period locus | 4 | 4 |
| Individual complex parameter | 4 or a continuum | 4 |

The first two rows count labels. The third and fourth use nested, nonempty compact connected cells in the plane, with distinct compatible prefixes separated and finitely many choices per level. These cells are the geometric setting for the argument. The theorem about components concerns the selected fixed-period locus inside the plane. It makes no assertion about components of the entire Mandelbrot set.

For a general omitted denominator $q_j$, replace four by $\varphi(q_j)$. Distinct complete histories select disjoint intersections. Every intersection is connected. Any connected subset of the limiting locus must stay in one cell at each depth. It therefore stays inside a single complete intersection. This proves that every history selects exactly one component, including before any shrinking estimate.

If that component contains distinct points $x$ and $y$, the distances to $x$ include the entire interval from zero to $d(x,y)$. There must be at least a continuum of points, and the plane supplies the matching upper bound. Consequently, **ruling out uncountably many parameters per record would already suffice to prove shrinking**. Enclosing compatibility by itself supplies no such bound.

The direction of proof matters. Even at one fixed omitted position, proving that the point count equals the totient for every possible retained record is equivalent to proving shrinking. Using that point count as an independent reason for shrinking would be circular. The component count is available earlier.

[Counting conventions](Resolution/Unit.lean) · [Connected components](Resolution/Components.lean#L142) · [Point-count equivalence](Resolution/Dichotomy.lean#L108) · [Three counts](Resolution/Conclusion.lean#L43)

## What the enclosing comparison resolves

Let $a$ be an attachment record, $N_n(a)$ its cell at depth $n$, and $F_a=\bigcap_n N_n(a)$ the full set of compatible parameters. A counting rule $u$ assigns one label to each compatible realization. Each distinct attained label counts once.

For a continuous reading $f$ of the parameter into a metric space, Lean proves the following equivalence.

**Every complete record counts as one value of $f$ if and only if a finite initial record can confine the values of $f$ to any prescribed positive tolerance, uniformly over all records.**

For the forward implication, the preimage of a small ball around the common value contains the entire intersection. Compact nesting puts a finite cell in that open set. Compactness of the product of the finite choices supplies a common depth. In the reverse direction two different values in a single intersection would remain distinguishable at every depth. Choosing the distance between them as the tolerance gives a contradiction.

This result recovers the diameter question when $f(c)=c$. If the unit is a particular coordinate, the theorem applies to that coordinate alone. A discontinuous assignment of units still obeys the exact counting rule. Continuity is needed for the stated passage to finite precision.

[Lean equivalence](Resolution/Reading.lean#L91) · [Part I recovery](Resolution/Unit.lean#L77)

## Hold the geometry fixed and change only the unit

One model retains a full vertical line segment for each complete record. The horizontal coordinate is fixed. The vertical coordinate ranges from zero to one.

| Declared unit | Number for that same complete record |
| --- | ---: |
| Whole segment | 1 |
| Distinct horizontal coordinate | 1 |
| Occupied quarter of the height | 4 |
| Occupied band, dividing the height into $k$ equal bands | Any specified positive integer $k$ |
| Individual point | A continuum |

No change in the compatible set is involved. The choice of unit defines the count. Declaring the segment one unit does not change either endpoint.

[Exact band counts](Resolution/Bands.lean#L46) · [Horizontal and vertical resolution](Resolution/Comparison.lean#L86)

## Hold the counting structure fixed and change the geometry

The second comparison tests the proposed derivation. Start from the unit square, with any prescribed schedule $q_j\ge2$, including unbounded schedules. Give the two families exactly the same legal rotations at every level. Use gaps so that distinct children are disjoint. Let $w_0=1$ and $w_{n+1}=w_n/(2q_n)$. Lean numbers the first attachment zero.

| Geometry at depth $n$ | Width | Height | Area | Complete intersection |
| --- | --- | --- | --- | --- |
| First family | $w_n$ | $2^{-n}$ | $w_n 2^{-n}$ | One point |
| Second family | $w_n 2^{-n}$ | $1$ | $w_n 2^{-n}$ | A unit segment |

Each finite cell is compact, connected and convex. Every child is a proper subset of its parent and may share part of its boundary. Each is the image of the original square under a continuous injection. Every finite history has the same permitted continuations, the same comparisons of cell overlap and the same geometric area in both constructions. The area of every branch tends to zero. This ordinary rectangular area is an additional measurement. R²D’s *area before radius* refers to the relationship defining the count.

When counting finer histories in units of an earlier prefix, every earlier label has the same number of finer realizations. Lean verifies that all relative counts of surviving classifications are preserved. Carrying inherited weights through an intermediate replacement also gives exactly the direct count. The construction uses the Part I comparison of count domains. No single finite stock of positive integer units across unlimited refinements is assumed.

The second family has diameter one in the maximum metric at every depth. In another example the diameter decreases strictly at **every** step and converges to one half. On the plane, the maximum distance and Euclidean distance give the same criterion for shrinking to zero. The formal rectangle calculations use the maximum distance.

These counterexamples rule out a derivation from the specified incidence and replacement data, even supplemented by every finite cell area. They are examples of the counting structure, with no claim that the rectangles are quadratic satellite copies.

[Composition and counts](Resolution/Counts.lean) · [Matching areas](Resolution/EqualArea.lean#L98) · [Independence](Resolution/Comparison.lean#L109) · [Strict decrease](Resolution/Strips.lean#L255)

## What can close the geometric argument

One alternative is a local geometric condition. At every genuine split where the selected child still has diameter at least $\varepsilon$, some point of its parent must lie at least $\delta(\varepsilon)>0$ away from that child. The same positive bound must work at all such splits. Infinitely many large children on a branch would then produce infinitely many separated points in the compact root. A finite cover rules this out. With infinitely many genuine splits the condition is also necessary. This supplies an exact geometric test. Verifying it for the actual satellites is a separate obligation.

The manuscript supplies a different route. For sufficiently large record denominators $p$, Jaswal’s Theorems 1.2 and 1.3 place the selected copy in a disk of radius $s_H p^{-1/5}$ or bound its diameter by $C s_H/\lfloor p^{\theta/2}\rfloor$. With $s_H\le 2$ and $\theta>0$, both diameter bounds tend to zero. Lean verifies this calculation, the complementary cases, passage to arbitrarily large records, shrinking of the whole nest, and the resulting agreement of counts for the parameter and the whole.

**The analytic bounds enter as hypotheses.** This project proves the implications and identifies the obstruction to a derivation from the counting structure alone. The two analytic estimates, the construction of the Mandelbrot tuning and wake data, and the proof of local connectivity remain external inputs to the discussion.

[Local criterion](Resolution/Packing.lean#L118) · [Two analytic alternatives](Resolution/Analytic.lean#L31) · [Application to the bounded critical orbit](Resolution/Conclusion.lean#L69)

## Sources

- Josh E. Baker and Julie A. Ellsworth, [R²D introduction](https://r2dscience.github.io/r2d-canon-publication/introduction/), [Part I, Axioms 3–6](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html) and [Addendum 187](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-187-even-a-point-requires-an-explanation.html), especially §§187.4–187.8.
- Josh E. Baker, [R²D Formal Foundations](https://github.com/r2dscience/r2d-lean/tree/8b8250b98703f8ab19b4cc0bacb8f011a4f00347). The package includes the published Addendum 187 Lean library and the three Part I modules Boundary, Carry and Inherited.
- Manvir Jaswal, *Local connectivity of the Mandelbrot set at satellite parameters with unbounded denominators*, manuscript dated December 21, 2026, Theorems 1.1–1.3 and §22.2, pp. 132–133. The supplied manuscript was consulted locally.
