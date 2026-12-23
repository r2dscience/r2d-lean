# How the proofs of Addendum 187 fit together

[Project](README.md) · [All 135 indexed theorems](Index.md) · [Application checks](Tests.lean)

## Corollary 187.3 · Count the points that survive one omission

**The period record fixes the denominator. It leaves the numerator unresolved.** Lean numbers the first attachment 0. Depth 0 is the whole set. The choice at index $j$ selects the copy at depth $j+1$. A signed turn is represented by its residue, so $-1/5$ has numerator 4.

1. [`period_quotient`](R2D187/Rotations.lean#L68) recovers $q_j=P_{j+1}/P_j$. [`fromPeriods_eq`](R2D187/Records.lean#L44) starts by allowing every valid schedule and proves that the complete period list reduces the problem to one schedule.
2. [`Candidates`](R2D187/Recovery.lean#L28) includes every point in every compatible intersection. All observed relative rotations, including the infinite tail after $j$, must agree. Each parent admits each legal next turn. This is part of the domain of the family.
3. [`witnesses`](R2D187/Recovery.lean#L63) fills each omitted position, leaves all others alone and selects a point in the resulting compact intersection. Different fillings select distinct points because the corresponding copies separate. [`one_omission_lower`](R2D187/Recovery.lean#L92) gives the lower bound, even when an intersection contains several points.
4. Shrinking makes these witnesses exhaustive. [`completionEquiv`](R2D187/Recovery.lean#L76) is a bijection between fillings and compatible points. [`finite_omissions`](R2D187/Recovery.lean#L82) counts the product of their choice sets. The singleton case is [`corollary187_3`](R2D187/Recovery.lean#L104).

The result has two further statements. [`corollary187_3_periods`](R2D187/Records.lean#L61) expresses the count entirely in terms of observed periods. [`SatelliteData.corollary187_3`](R2D187/Satellites.lean#L76) counts complex parameters whose critical orbits are bounded, given the specified satellite inputs.

| Omitted denominator | Before shrinking | Under shrinking |
| --- | --- | --- |
| 2 | At least one point | [Exactly one](R2D187/Recovery.lean#L108) |
| 5 | [At least four](R2D187/Recovery.lean#L115) | [Exactly four](R2D187/Recovery.lean#L121) |
| $q_j\ge 2$ | At least $\varphi(q_j)$ | Uniqueness [if and only if](R2D187/Recovery.lean#L126) $q_j=2$ |

### Arbitrary omissions

Write $E=\{j\in U:q_j>2\}$ for the omitted positions with genuine choices. Restoring every forced denominator-two turn [leaves the candidate set unchanged](R2D187/Omissions.lean#L22). Under shrinking, the exact classification is

| Condition | Number of points |
| --- | --- |
| $E$ empty | [One](R2D187/Omissions.lean#L54), even if $U$ is infinite |
| $E$ finite | [The product](R2D187/Omissions.lean#L68) $\prod_{j\in E}\varphi(q_j)$ |
| $E$ infinite | [The cardinality of the real line](R2D187/Omissions.lean#L80) |

The infinite case embeds every infinite binary sequence by choosing the two signs at distinct available positions. A sequence of natural numbers encodes every address. The two bounds coincide. The lower bound uses cardinal numbers throughout, since Lean's natural-number cardinality convention assigns zero to infinite types.

## Theorem 187.1 · Periods and attachment histories

[`advance_minimal_period`](R2D187/Rotations.lean#L110) proves that each reduced rotation returns a ray label for the first time after exactly $q$ steps. The numerical period update for satellite components is supplied by the application. [`period_product`](R2D187/Rotations.lean#L51) and [`card_rotation_prefix`](R2D187/Rotations.lean#L60) give the two products in equation (187.2). Two successive factors of five give period 25 and sixteen histories.

A [`Nest`](R2D187/Nests.lean#L18) has nonempty compact cells, depends only on the choices made so far, and separates different prefixes. [`Nest.exists_mem`](R2D187/Nests.lean#L36) gives a point on every complete branch by compactness. [`Nest.point_injective`](R2D187/Nests.lean#L55) gives distinct points for distinct branches. Selecting one witness per branch uses classical choice.

Unbounded denominators give infinitely many choices of sign beyond every finite depth. In the complex plane [`planar_continuum`](R2D187/Continuum.lean#L85) proves both cardinal bounds before shrinking. [`theorem187_1`](R2D187/Continuum.lean#L117) accepts an arbitrary legal finite tuple and adds uniqueness for every complete address under shrinking. [`no_period_decoder`](R2D187/Topology.lean#L63) rules out a single function that recovers every point from the common period record.

## Theorem 187.2 · Precision in both directions

[`theorem187_2`](R2D187/Topology.lean#L20) quantifies over all points of each finite cell. The forward proof covers the compact product of finite choices by the increasing open sets of branches already below the tolerance. A single depth works for every branch. The reverse proof uses positive separation of the finitely many distinct compact cells. This direction works before shrinking.

[`precision_and_cardinality`](R2D187/Topology.lean#L28) combines the results. For any positive tolerance, every sufficiently deep prefix has a compatible set of smaller diameter and still contains a continuum of points. [`Nest.homeomorph`](R2D187/Nests.lean#L159) identifies the address space with the resulting subspace. [`cantor_locus`](R2D187/Topology.lean#L93) proves nonemptiness, compactness, perfectness and total disconnectedness. Every connected component in this subspace is a singleton, and every neighborhood contains another point.

## The geometric inputs

The [bounded critical orbit definition](R2D187/Mandelbrot.lean#L30) gives equation (187.1). Lean proves the [escape criterion](R2D187/Mandelbrot.lean#L63), [compactness](R2D187/Mandelbrot.lean#L82) and [cardinality](R2D187/Mandelbrot.lean#L104) of the full locus.

[`SatelliteData`](R2D187/Satellites.lean#L26) specifies a nested family indexed by all allowed relative rotations, with this locus at its root. Each finite cell is the image of a continuous injection from the locus. This yields a [compact copy of the same cardinality](R2D187/Satellites.lean#L41). For children with distinct roots, [`Wake.disjoint`](R2D187/Wakes.lean#L60) derives separation from connectedness and the stated facts about the wake boundary, ambient locus and parent. [`Nest.ofWakes`](R2D187/Wakes.lean#L106) propagates it to all later depths.

[`RecordEstimate`](R2D187/Records.lean#L23) requires small diameter along sufficiently large new maxima on each branch. [`large_record`](R2D187/Records.lean#L15) supplies such maxima, and [`shrinks_of_records`](R2D187/Records.lean#L27) yields shrinking. One can also use diameter convergence directly through [`Nest.shrinks_iff_diam_tendsto`](R2D187/Nests.lean#L109). No uniform rate is imposed.

The [canon sources](https://github.com/r2dscience/r2d-canon-publication/blob/6ac67bbb3d4ef58cdf5fb2fe798c66693a36b3e3/addenda/addendum-187-even-a-point-requires-an-explanation.md#sources-and-canonical-connections) identify the complex-dynamics inputs from Jaswal and Milnor. Their construction of the relevant satellites, the period law for components, the geometric hypotheses on wakes and tuning, and the analytic proof of shrinking are external to this project. Local connectivity at a parameter in the full Mandelbrot set is a separate assertion. The component periods used here impose no claim of periodicity on its critical orbit.

### Why the geometric condition matters

The first [symbolic model](R2D187/Model.lean#L49) recovers one address in the product metric. The [second](R2D187/Model.lean#L76) retains an extra tag in every cell. Each complete intersection contains exactly two points, with the same schedule and admissible turns as before. These models test the hypotheses of the abstract nest theorem. They make no claim about the occurrence of such tags in the parameter plane.

## Equation (187.4) · The coastline

[Four planar similarities](R2D187/Coastline.lean#L27) send the unit segment to the four edges of the first Koch polygon. The completed curve is the closure of the recursively generated vertices. Lean counts the $4^n$ segment occurrences, sums their lengths and scales the actual diameter of each selected subarc. [`two_limits`](R2D187/Coastline.lean#L195) proves both limits for every positive starting length.

Every complete address has [one point](R2D187/Coastline.lean#L202) and [every point has an address](R2D187/Coastline.lean#L301). [Adjacent pieces can share a point](R2D187/Coastline.lean#L284). This is why the satellite proof needs separation. The two [opposite endpoints](R2D187/Coastline.lean#L255) remain a full ruler length apart with identical counts, lengths and diameters at all depths. [`no_decoder`](R2D187/Coastline.lean#L261) proves that these readings cannot recover every point.

These are statements about a specified geometric construction. They assign no unlimited physical resolving power to a ruler on a natural coast.
