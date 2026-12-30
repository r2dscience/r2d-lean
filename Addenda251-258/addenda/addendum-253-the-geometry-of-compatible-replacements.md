---
r2d_id: "addendum-253"
title: "R²D Addendum 253 — The Geometry of Compatible Replacements"
subtitle: "How three binary readings fit together and where arithmetic height enters"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 253
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-30"
promotion_basis: "explicit_author_authorization_2026-12-30"
date: "2026-12-30"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 30, 2026

**Status** Author-approved for canon publication

## Abstract

Place four compatible realizations at $00,01,10,11$. Read the first digit, read the second digit, or ask whether the digits are different. Each question defines two classes of two. Any two questions suffice to identify the realization. The third answer is then determined.

Which geometry preserves all three comparisons? Inside any one pair of readings, a probability space is sufficient. Trying to preserve the identifications between the three pairs changes the problem.

**Counting compatible replacements supplies both a natural width and a finite model of how charts fit together.** Width comes from multiplicity under independent repetition. The geometry must also retain which classifications agree. A further arithmetic test asks whether a comparison changes after reduction at a place.

![Color marks class membership. Every pair of readings identifies all four positions, even though each reading alone loses one digit.](figures/Addenda251-258/253-partitions.png)

## 253.1 What the chart counts

A boundary specifies $\Omega$ and the joint readings that are admissible. Let $N=|\Omega|$ and let the nonempty classes of $q$ have sizes $W_i$. Grouping the terms in the proposed definition of `ent` gives

$$
H(q)=\frac1N\sum_i W_i\log\frac{N}{W_i}.
$$

A family of readings is a chart when the map to the product of their label sets is bijective. In the language of R²D Part I, the enclosure admits every combination exactly once. Each reading with $k$ labels has class size $N/k$ and entropy $\log k$. Independence follows from uniform counting in this particular joint domain.

Why take a logarithm? Suppose the squared width $v(k)$ is nondecreasing and $v(kl)=v(k)+v(l)$ for unrestricted products. For $k>1$ choose $m$ so that $2^m\le k^n<2^{m+1}$. Then

$$
m v(2)\le n v(k)\le(m+1)v(2).
$$

Divide by $n$ and let $n$ grow. Since $m/n\to\log_2 k$, this determines $v(k)=v(2)\log_2 k$, including $v(1)=0$. We choose $v(2)=\log 2$. The additive product rule and the unit are explicit inputs.

## 253.2 Building a score by counting

Choose two independent uniform positions. For a coordinate with $k>1$ labels, let $I$ be the indicator that the labels agree. The raw score $kI-1$ is $k-1$ on the $k$ matching ordered pairs of labels and $-1$ on the other $k(k-1)$ pairs. Its mean is zero and its mean square is $k-1$. Therefore

$$
D=\sqrt{\frac{\log k}{k-1}}\,(kI-1)
$$

has variance $\log k$. A one-label reading receives score zero. Coordinate scores are independent inside one chart. For $n$ independent repetitions use $n^{-1/2}\sum_{s=1}^nD_s$. The central limit theorem gives the prescribed independent centered Gaussians in the limit. For a finite vector of readings, independence at every repetition makes the joint characteristic function a product, so the one-dimensional result suffices.

The binary case admits an exact check before the limit. Divide out $\sqrt{\log 2}$ and let $E_n(z)$ be the sum of squared endpoints over all sign records of length $n$ starting at $z$. Then

$$
E_0(z)=z^2,\qquad E_{n+1}(z)=E_n(z+1)+E_n(z-1).
$$

Substitution gives $E_n(z)=2^n(z^2+n)$ by induction. Thus the variance of the normalized binary experiment is already correct at each positive length. The limiting step concerns the shape.

![Normalized binary histograms at three lengths. The variance is fixed throughout. The curve gives the limiting normal density.](figures/Addenda251-258/253-gauss.png)

## 253.3 Three charts on four positions

On $\mathbb F_2^2$ let the three readings be $x,y,x+y$. Any two form a chart. A weighted flag records a cut for each threshold of the weighted score. The proposed `chart_congr` rule compares the equivalence relations obtained by retaining all readings with coefficient at least $a$, for every $a$.

**Proposition 253.1.** A single classical probability space cannot realize the three chart laws with those identifications.

**Proof.** Weights $(1,0)$ identify each individual reading in both charts where it occurs. Weights $(1,1)$ identify the complete four-position classification in all three. On a common probability space the three centered normal variables $X,Y,Z$ would be pairwise independent with positive variance $\log 2$. The common sums would satisfy

$$
X+Y=X+Z=Y+Z\qquad\text{almost surely}.
$$

Indeed equality of the cuts at the countably many rational thresholds suffices. Cancellation gives $Y=Z$ almost surely, whereas independence gives $\operatorname{Var}(Y-Z)=2\log 2>0$. $\square$

This obstruction concerns the simultaneous identifications. The three original binary questions coexist on four positions without difficulty.

## 253.4 A lattice that realizes the three charts

**Proposition 253.2.** The subspaces of the binary plane, averaged over two ordered Gaussian values, realize the local event and chart-identification rules for the three pairs.

**Construction and proof.** Assign one of the three distinct lines to each reading. Denote the zero subspace and whole plane by $0$ and $P$. Two distinct lines intersect in $0$ and span $P$. Use dimension divided by two for rank. For three distinct lines,

$$
L_1\cap(L_2+L_3)=L_1,\qquad
(L_1\cap L_2)+(L_1\cap L_3)=0 .
$$

The lattice is nondistributive. Within a pair, the four elements $0,L_i,L_j,P$ do form a Boolean algebra.

Take two independent centered Gaussian draws of variance $\log 2$. Call the larger $h$ and the smaller $l$. For a chart ordered as $(i,j)$ assign $(h,l)$ to $L_i$ and $(l,h)$ to $L_j$. For every Borel event take the span of the lines whose assigned pair belongs to the event. Intersections and unions within this chart give meets and joins. The expected normalized dimension is the probability of the event, since conditional on the ordered values each assignment has probability one half.

The weighted values on the two lines differ by

$$
(ah+bl)-(al+bh)=(a-b)(h-l).
$$

For unequal weights the intermediate cut therefore selects the line of the larger coefficient. For equal weights the cut tests only the common sum. These are precisely the alternatives retained by the coefficient thresholds. Working with measurable subspace assignments modulo equality almost everywhere gives all three chart laws on one lattice. $\square$

## 253.5 How far the linear construction extends

There is a useful finite construction for general direct-sum readings over a fixed prime field. For $A=\mathbb F_p^m$ let $I$ be the augmentation ideal of its group algebra over $\mathbb F_p$. With $u_v=[v]-1$ we have $u_{v+w}=u_v+u_w$ modulo $I^2$ and $u_v^p=0$. A basis gives

$$
\operatorname{gr}_I\mathbb F_p[A]\simeq
\mathbb F_p[u_1,\ldots,u_m]/(u_1^p,\ldots,u_m^p).
$$

The basis elements generate and the $p^m$ possible monomials account for the full dimension. Indeed they span the group algebra by expansion of $[v]$ in the basis translations, and $I$ is nilpotent since exponents are bounded. For a decomposition $A=\bigoplus_j A_j$, let $d_j=\dim A_j$. Take $n$ independent tensor copies. With $N_j$ the total degree of block $j$, set

$$
S_j=\sqrt{\frac{\log p}{bn}}\,(n\mu d_j-N_j),
\qquad \mu=\frac{p-1}{2},\quad b=\frac{p^2-1}{12}.
$$

Uniform dimension counting makes each exponent a uniform digit from $0$ through $p-1$. Hence the scores have variance $d_j\log p$ and Gaussian limits. At finite depth the span selected by any weighted upper cut is independent of the adapted basis. Indeed the kernels at all coefficient thresholds specify the filtration by lower weights. A basis vector of weight $c$ expands into vectors of weights at most $c$ in another adapted basis. Weighted degree can only decrease, the centering term is unchanged, and the minus sign preserves membership in an upper cut. Reverse the changes of basis to obtain equality.

This gives a simultaneous construction of these finite linear cuts and their limiting rank laws. Extending the affine action to arbitrary permutations is a separate requirement.

**Eight-position test.** On the binary cube let $T$ flip the last digit. Let $H$ exchange the last two digits just when the first is 1. Both are involutions. Direct substitution gives

$$
THTH(a,b,c)=(a,b+a,c+a).
$$

If translations act trivially on the entire lattice, a permutation action extending this convention must send $THTH$ to the identity. But the displayed linear shear changes agreement on the second digit, as $(0,0,0)$ and $(1,0,0)$ demonstrate. In the graded model those two linear readings belong to a common independent chart and have different zero cuts. Thus the convention of making translations invisible on the entire lattice cannot extend unchanged.

## 253.6 A digit test for lattice comparisons

For high and low readings of integers let the low block have $L$ possibilities, so $0\le x,y<L$. A shear $y\mapsto y+mx$ with fixed nonnegative integer $m$ sends at most $m+1$ different carries to the high block, since

$$
0\le\left\lfloor\frac{mx+y}{L}\right\rfloor\le m .
$$

For $m=L$ the same quotient is exactly $x$. A fixed multiplier 6 therefore allows at most seven carries as $L$ grows. A multiplier equal to the block length distinguishes all $L$ possibilities.

![At block length 13 the fixed multiplier transmits at most seven carries. Shifting by an entire block transmits all thirteen digits.](figures/Addenda251-258/253-carries.png)

For a fixed integral matrix, the range of each output coordinate of the shear as the low digits vary has length at most $(1+\sum_j |m_{ij}|)(L-1)$. Its possible high readings are bounded independently of $L$. The inverse shear uses the negative matrix and has the same bound. This is the finite estimate used in comparing digit lattices for fixed integral transformations. A bounded carry count alone does not prove all the lattice, scale and uniqueness requirements of the absolute system.

## 253.7 Why a further comparison is required

**Theorem 253.3.** In the proposed heighted system, the closure of the chart cuts under finite meets and joins, height-preserving transport and rank-metric limits has height zero. An increase in the intersection rank of two cuts after reduction precludes both belonging to that closure.

**Proof.** Each chart cut has zero height by `ht_chart`. For cuts $X,Y$ the height is nonnegative and submodular,

$$
h(X\wedge Y)+h(X\vee Y)\le h(X)+h(Y).
$$

If the right side vanishes, both terms on the left vanish. Transport preserves the value by hypothesis. Lower semicontinuity makes the zero set closed. Finally `meet_neutral` fixes the intersection rank of every pair of zero-height cuts under reduction. Its contrapositive proves the last assertion. $\square$

A reading can consequently become wider at every replacement while remaining at zero arithmetic height. Addendum 254 asks what it costs arithmetically to distinguish two geometrically separated readings. Addendum 258 returns to the information retained by a zero-height reference.

## 253.8 Proof scope and sources

`R2D.Addendum253` proves the score and repetition identities, the six ordered chart bijections, the cancellation step, the diamond and event calculations, the cube obstruction, the two digit bounds and the general closure theorem. `Background` records the height hypotheses. The theorem `neutral` works by induction on how the cut was constructed. The theorem `reduction_test` rules out a second generated cut whenever a reduction changes the intersection rank with a generated first cut. The probability arguments, the graded construction for arbitrary primes and the interpretation of the external specification are proved or identified in the text. No existence theorem for that specification follows from these arguments.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458).
- `constantterm/gln`, [entropy and charts](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L27835-L27843), [chart laws](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L27890-L27900) and [height and reduction laws](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L27990-L28009).
- MIT, [The multivariate central limit theorem](https://courses.edx.org/asset-v1%3AMITx%2B18.6501x%2B1T2022%2Btype%40asset%2Bblock%40lectureslides_chap3-annot.pdf#page=34).

[Lean source for Addendum 253](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum253.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-253.pdf)
