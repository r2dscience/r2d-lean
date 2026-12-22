# Proof guide

[Project overview](README.md) · [Index of all 153 named theorems](Index.md) · [Clean build](Verification.txt)

## Three tables with the same partial counts

[Addendum 183, Section 183.2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-183-enclosing-compatibility-and-the-spectral-value.html) fixes any seven switches and counts four realizations of their two possible completions. Subtract two from each complete count. The two differences now sum to zero, so changing one switch reverses the sign. If the difference with every switch off is $c$, then a setting with $k$ switches on has $2+c(-1)^k$ realizations. Positivity and integrality force $c$ to be $-1$, $0$ or $1$.

[ParityConverse.classification](R2DSpectral/ParityConverse.lean#L87) proves both directions for any positive number of switches. [proper_iff_edges](R2DSpectral/ParityConverse.lean#L202) proves that matching all counts with one free switch is equivalent to matching every partial count with at least one free switch. [eight_all_counts](R2DSpectral/ParityConverse.lean#L209) gives the result for eight switches. [coefficient_unique](R2DSpectral/ParityConverse.lean#L115) distinguishes the three tables, and [reverse_first](R2DSpectral/ParityConverse.lean#L128) exchanges the two nonzero coefficients by relabeling one switch.

## From enclosing comparisons to values

Fix a finite set $U$ of sites with positive scale $\delta$. In the planar interpretation, $\delta$ is half the perimeter of the convex hull, with the length assigned to a segment. For each nonempty subset $I$ of sites, give a common binary label the width $\Delta(I)$. The proof works with any specified finite family of reference coordinates and widths satisfying the hypotheses.

A candidate price $h$ for a target assigns it the positive number $2^{h/\delta}$. Each binary reference is assigned $2^{\Delta(I)/\delta}$. Independent products multiply these numbers. Alternatives tagged at every site add them. The same assignment must work for all composite comparisons.

In [Joint.lean](R2DSpectral/Joint.lean), an arrow $P\to Q$ means that the input expression $P$ can supply the output $Q$. Two properties enter [Whole.Stage](R2DSpectral/Whole.lean).

1. **Soundness.** Every actual arrow satisfies $F(P)\ge F(Q)$ at each raw spectral point.
2. **Strict comparison.** If $F(P)>F(Q)>0$ at every raw point, one positive integer $k$ suffices for $k$ tagged copies of $P^{\otimes n}$ to supply $Q^{\otimes n}$ for every positive $n$.

These hypotheses concern the uncalibrated finite spectrum. The conclusion concerns the calibrated systems extending to every larger enclosure.

### Theorem 1. Joint projection

A candidate outside a compact joint image can be separated from it by an integer polynomial. Lean constructs a grid point using floors, bounds the rounding error, then expands the squared distance into a difference of two polynomials with nonnegative integer coefficients. Add a unit on each side. Both expressions are then positive. Across the actual image one expression strictly dominates. At the proposed values the order reverses.

Strict comparison gives an arrow with fixed overhead. Taking enough copies at the proposed values overwhelms that overhead. This gives one explicit type of finite witness against the proposal. The proof establishes existence and makes no complexity or termination claim for finding a witness.

[Extension.lean](R2DSpectral/Extension.lean) uses the finite intersection property of compact spaces. Every finite group of constraints fits in some larger enclosure. Its reading restricts to each enclosure in the group. A coherent family then satisfies the entire collection. No surjectivity of restriction maps is needed. [Whole.lean](R2DSpectral/Whole.lean) combines this with the finite test and the normalization law on subsets.

## Theorem 2. Operational extrema

Let $T$ be a target. Write $B$ for a product of independently shared labels. Write $A$ for a tagged sum of products $Y_j$. The reference prices are

$$
w(B)=\sum_i\Delta(I_i)\log_2 d_i,\qquad
W_U(A)=\delta\log_2\left(\sum_j 2^{w(Y_j)/\delta}\right).
$$

For a fixed placement, the extrema taken over coherent systems satisfy

$$
\max_H H(T)=\inf_{A\to T^{\otimes n}\otimes B}
\frac{W_U(A)-w(B)}{n},
$$

$$
\min_H H(T)=\sup_{T^{\otimes n}\otimes A\to B}
\frac{w(B)-W_U(A)}{n}.
$$

Here $n$ is positive and the comparisons can use arbitrary finite enlargements. In the upper formula $B$ is an independent output. In the lower formula $A$ is an additional input. Full-site tags are preserved even if the two alternatives have identical entries.

[Bounds.certificate](R2DSpectral/Bounds.lean) gives the target unit value when computing only the reference part of a comparison. [Grammar.lean](R2DSpectral/Grammar.lean) fixes the number of target copies in every branch. [Expansion.lean](R2DSpectral/Expansion.lean) proves that the factorization into target copies and references holds over every commutative semiring. This includes the intended reading in tensor classes once mutual restriction, product and direct sum supply that structure.

### The integer construction used in Lean

The written research argument bounds a function by a sum of positive Laurent monomials. The formal proof works directly in logarithms. Let $z_i$ be the log readings of the reference coordinates and let $a_i$ be their calibrated values in the same units. Write $f$ for the log target reading in the upper argument and its negative in the lower argument.

For a strict bound $r$ on the calibrated fiber, compactness gives one natural number $L$ such that at each point some $i$ satisfies

$$
 f < r + L|z_i-a_i|.
$$

Use both signs $\sigma=\pm1$ for each reference. For positive $n$ make the branch

$$
 b_{i,\sigma}(z)=
 \left\lceil nr-nL\sigma a_i\right\rceil+nL\sigma z_i.
$$

At each point at least one branch exceeds $nf$. At calibration every branch costs less than $nr+1$. Negative exponents correspond to products on the opposite side of the comparison. [Reference.lean](R2DSpectral/Reference.lean) combines their denominators into one product before taking the tagged sum.

For $p$ reference coordinates the tag costs at most $\log_2(2p)$ beyond the largest branch. The rounding and tag costs per copy are therefore less than or equal to $(1+\log_2(2p))/n$. A second power removes the fixed overhead of strict comparison. This proves sharpness for either sign.

The input syntax uses binary subset labels and positive integer full-site labels. This smaller family already attains the two limits. [Transfer.lean](R2DSpectral/Transfer.lean) proves that adding any further sound comparisons preserves both extrema. [Extrema.lean](R2DSpectral/Extrema.lean) combines the finite witnesses with compactness to obtain the global formulas. Upper and lower extrema can be witnessed by different systems. The argument does not imply that every value between them occurs.

## Integer counts and actual linear maps

[Integers.lean](R2DSpectral/Integers.lean) clears a denominator at each site. The product of these denominators multiplies the entire output. Moving negative terms across each equality gives balances of natural counts. One family of matrices and one positive multiplier work simultaneously for all entries.

The field-extension result for the joint spectrum is a separate input. The theorem **change_of_system** proves the transfer when the joint images and calibrations agree. It does not require identical arrows over two different fields.

[RankExample.lean](R2DSpectral/RankExample.lean) and [RankExtrema.lean](R2DSpectral/RankExtrema.lean) realize the two-site diagonal comparison. A size-$n$ identity factors through a space of dimension $m$ exactly when $n\le m$. This supplies strict comparison with overhead one. Both extremal formulas give $\log_2 n$ at unit separation.

## Sources

- Josh E. Baker, [R²D Addendum 182, Counting Before the Shared Index](https://github.com/r2dscience/r2d-canon-publication/blob/7bbbcfb448261904ae1be10f36cf16a82ced9fbb/addenda/addendum-182-counting-before-the-shared-index.md).
- OpenAI, [Arithmetic tensor geometry, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L269) and [Spectral comparison and scalar extension](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L590-L658).
- OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors, §2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex). Normalization on subsets, strict spectral comparison and field extension.
- Avi Wigderson and Jeroen Zuiddam, [Asymptotic Spectra, Theorem 4.16](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_2025.pdf#page=53). Extension of spectral points along order embeddings.
