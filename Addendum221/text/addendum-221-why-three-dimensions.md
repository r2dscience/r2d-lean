---
r2d_id: "addendum-221"
title: "R²D Addendum 221 — Why Three Dimensions?"
subtitle: "The geometry of a change in correspondence"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 221
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-28"
promotion_basis: "explicit_author_authorization_2026-12-28"
date: "2026-12-28"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 28, 2026  
**Status:** Author-approved for canon publication

## Abstract

A joint count can change while every separately reported total remains fixed. For a finite catalogue of distinct answers to binary questions, let $p$ count the independently variable separate totals at fixed grand total and let $c$ count the additional independent changes of correspondence. If $c>0$, the catalogue contains at least four answers and $p\ge2$. Equality $p=2$ forces exactly four answers and $c=1$.

A balanced enclosing multiplicity supplies a common comparison of differences between records. The limiting number of distinct projected answers admitted at logarithmic multiplicity threshold $s$ is proportional to $s^{p/2}$ after normalization. The redistribution requirement of Addendum 199 selects $p=2$. If correspondence can change at fixed separate totals, the complete comparison then has three independent variations. Its projected and complete counts give the area and volume laws of one Euclidean geometry. Ratios of squared distances can be recovered by ranking integer counts of compatible completions. The identification of these distinctions with physical places requires a separate test of the enclosing comparison.

## 221.1. A change at fixed separate totals

In the orbital comparison of [Addendum 218, §9](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-218-when-the-moon-returns.md#L328-L370), suppose one term is semidiurnal and one diurnal. One term has an additional radial mark. Both records below satisfy these requirements.

| Assignment | Semidiurnal, plain | Semidiurnal, marked | Diurnal, plain | Diurnal, marked |
|:---|---:|---:|---:|---:|
| $A$ | 1 | 0 | 0 | 1 |
| $B$ | 0 | 1 | 1 | 0 |

The separate totals agree. Even the number of arrangements of the two entries in two distinguishable roles agrees. Which term carries the radial mark remains distinguishable in the joint record. This is the unit exchange of [Addendum 220, §7](../../Addendum220/text/addendum-220-why-three.md).

Holding both margins fixed permits one independent variation here. The enclosing comparison can also admit differences of the margins themselves. To determine how many independent variations are required, first allow an arbitrary number of binary questions.

**Definition 221.1 (Separate and joint counts).** Let $X\subseteq\{0,1\}^q$ contain the $d\geq 1$ different joint answers admitted by an enclosing boundary. Each joint answer has one place in $X$. Its count $n_a$ in a record may exceed one. A question with several possible answers can be represented by the binary indicators of its answers.

The grand total is $N=\sum_a n_a$ and the separate totals are the components of $\sum_a n_a a$. For differences at fixed $N$ define

$$
\begin{aligned}
H&=\left\{h\in\mathbb R^X:\sum_a h_a=0\right\},&
Fh&=\sum_a h_a a,\\
p&=\operatorname{rank}(F|_H),&
c&=\dim\ker(F|_H)=d-1-p.
\end{aligned}
\qquad (221.1)
$$

The dimension $c$ counts independent changes invisible in the separate totals. With all nonnegative record counts admitted at sufficiently large totals, such a change exists precisely when $c>0$. Indeed, the defining equations have integer coefficients. Rational elimination and clearing denominators give a nonzero integer difference whenever the real kernel is nonzero. Its positive and negative parts furnish two records of the same total. Additional restrictions on realizations can exclude particular differences.

## 221.2. The minimum complete comparison

**Theorem 221.1 (Number of joint answers).** If $c>0$, then

$$
p+2\le d\le 2^p.
\qquad (221.2)
$$

Consequently $p\ge2$ and $d\ge4$. If $p=2$, there are exactly four joint answers, $c=1$, and the full count at fixed total has three independent variations.

**Proof.** The lower bound follows from (221.1). Choose $p$ questions whose restrictions to $H$ span the restrictions of all the questions. If two answers $a,b$ agree on those $p$ questions, the difference of their unit records $e_a-e_b$ annihilates every chosen question. It therefore annihilates every question. Since the entries of $X$ are distinct, $a=b$. The chosen questions separate the catalogue and allow at most $2^p$ answers.

For $p=0$ or $p=1$ the bounds are incompatible. At $p=2$ they coincide at four. Hence all four binary combinations occur and $c=4-1-2=1$. $\square$

Order those four combinations as $00,01,10,11$. Any difference preserving both margins is $k(1,-1,-1,1)$. A further binary question with values $a,b,c',d'$ leaves this difference invisible for $k\ne0$ precisely when

$$
a+d'=b+c'.
\qquad (221.3)
$$

If the common sum is zero or two the question is constant. If it is one the question repeats one of the chosen questions or its complement. Every other binary question distinguishes the change of correspondence and raises the rank of the separate reading.

Theorem 221.1 uses no angular equality. In particular the three-cell comparison that attains the magic angle in Theorem 220.2 has $p=2$ and $c=0$. The separate totals together with the grand total already determine its entire record.

## 221.3. The three signed comparisons

The four answers admit exactly three partitions into two equal classes, up to exchanging the names of the classes. In the notation of equation (220.9), the counts of the four answers are $u,v,w,z$.

| Reading | Positive class | Negative class | Contrast |
|:---|:---:|:---:|:---|
| First answer | $00,01$ | $10,11$ | $R=u+v-w-z$ |
| Second answer | $00,10$ | $01,11$ | $C=u-v+w-z$ |
| Agreement | $00,11$ | $01,10$ | $D=u-v-w+z$ |

For one entry the product of the first two signs gives the third. For a collection of entries, the sum of those products is generally undetermined by the two separate sums. At fixed $N$ the three contrasts recover every cell.

$$
\begin{aligned}
4u&=N+R+C+D,& 4v&=N+R-C-D,\\
4w&=N-R+C-D,& 4z&=N-R-C+D.
\end{aligned}
\qquad (221.4)
$$

The three sign rows are mutually orthogonal, each has squared length four and each sums to zero. Adding a multiple of one row to a record changes its own contrast by four times that multiple and preserves the others whenever the new record is admissible. The same orthogonality gives

$$
4(u^2+v^2+w^2+z^2)=N^2+R^2+C^2+D^2.
\qquad (221.5)
$$

Permuting the four answers permutes the three pairings and can reverse their orientations. Which one is lost in a particular projection depends on the two comparisons retained there.

The four single answers give the sign triples

$$
(1,1,1),\quad(1,-1,-1),\quad(-1,1,-1),\quad(-1,-1,1).
\qquad (221.6)
$$

Each has squared length three, and the inner product of any distinct pair is $-1$. They form a regular tetrahedron whose opposite edge midpoints determine the three axes. Each vertex direction makes the acute angle $\arccos(1/\sqrt3)$ with each unoriented axis.

For the endpoint classification of [Addendum 220, §3](../../Addendum220/text/addendum-220-why-three.md), each axis labels the two edges along which the corresponding sign is unchanged. The three profiles in (220.4) are orthogonal with equal squared norm eight. Mapping their unit vectors to the three positive axes is an isometry on their span. It sends the normalized enclosing sum to $(1,1,1)/\sqrt3$. This identifies the angle in (220.5) with the vertex comparison. The difference between two vertices has one zero component and two components of magnitude two. A transfer of one occurrence between answers accordingly has squared directional projections $0,1/2,1/2$ after normalization.

## 221.4. Reversible changes and loss of a distinction

Suppose an enclosing comparison permits composition and reversal of net count differences across increasing finite capacities. Let $L\subseteq\mathbb Z^3$ be their additive group. Suppose cyclic exchange of the three comparisons and simultaneous reversal of any two signs preserve $L$. These operations are induced by permutations of the four answers of (221.6).

**Theorem 221.2 (Separation under exchange).** If $L$ contains a nonzero difference, then $b\mathbb Z^3\subseteq L$ for some positive integer $b$. Suppose the reading identifies two differences precisely when their difference lies in a subgroup $K\subseteq L$ invariant under the same exchanges. Either the reading distinguishes every difference or its number of classes is bounded by a finite constant.

**Proof.** Move a nonzero component into the first position by cyclic exchange. Add the image obtained by reversing the other two signs.

$$
(x,y,z)+(x,-y,-z)=(2x,0,0).
\qquad (221.7)
$$

Reversal, cyclic exchange and addition give every triple of multiples of $2|x|$. Apply the same argument to $K$ if it contains a nonzero difference. For the resulting $b$, equality of all three residues modulo $b$ implies equality of readings. This leaves at most $b^3$ classes. If $K$ is zero, the reading separates all the differences. $\square$

A finite version needs only the operations in (221.7). If zero can be distinguished from every first-axis step $2,4,\ldots,2r$, no invisible nonzero difference can have all three components bounded in magnitude by $r$, provided the required exchanges and sums are admitted.

An involution exchanging the members of both pairs has order two. An additive displacement assigned directly to it would satisfy $2v=0$. The accumulated displacement in this comparison is a difference of counts.

The same symmetries constrain a quadratic ruler. Invariance under double sign reversals removes all off-diagonal coefficients from its symmetric matrix. Cyclic exchange equates the three diagonal coefficients. A positive definite quadratic ruler therefore has a single scale. Symmetry alone also permits $x^4+y^4+z^4$, which gives $625$ at $(5,0,0)$ and $337$ at $(3,4,0)$. The next construction derives a limiting quadratic comparison from the enclosing multiplicity.

## 221.5. A single enclosing multiplicity for all record pairs

Return to the $d$ joint answers of §221.1. For a positive integer $m$, assign each answer exactly $2m$ occurrences in $2dm$ distinguishable roles. Admit all arrangements with these totals. Divide the roles into two specified halves of size $dm$. Write $E=(m,\ldots,m)$. The records in the two halves are

$$
U=E+h,\quad V=E-h,\quad
\sum_i h_i=0,\quad h_i\in\mathbb Z,\quad |h_i|\le m.
\qquad (221.8)
$$

**Definition 221.2 (Multiplicity of a division).** Denote by $W_m(h)$ the number of arrangements yielding the division in (221.8) and by $\Omega_m$ the total multiplicity of the catalogue. Counting the assignments to the two halves independently once their counts are specified gives

$$
\begin{aligned}
W_m(h)&=\frac{((dm)!)^2}{\prod_i (m+h_i)!(m-h_i)!},\\
\Omega_m&=\frac{(2dm)!}{((2m)!)^d}=\sum_h W_m(h).
\end{aligned}
\qquad (221.9)
$$

The sum follows because every arrangement in the enclosing catalogue has one specified division. At fixed $m$ the entire catalogue persists as $h$ varies. Its divisional multiplicities need not be equal.

For any two records $A,B$ of equal total, require the same division to supply the two compensations

$$
A+U=B+E,\qquad B+V=A+E.
\qquad (221.10)
$$

Both equations reduce to $h=B-A$. Thus a completion is available precisely when $|B_i-A_i|\le m$ in every cell. Interchanging the records exchanges the two halves. Translating the two records by the same admissible amount leaves their set of completing arrangements unchanged.

For the opening records and $m=2$, $h=(-1,1,1,-1)$. The completing counts are $(1,3,3,1)$ and $(3,1,1,3)$. Each half admits $8!/(3!3!)=1120$ arrangements. There are $1120^2$ completions in this comparison. Another record pair is tested against the same catalogue.

## 221.6. Selection by the projected count

Define the logarithmic deficit and the receiving count for $s>0$ by

$$
\begin{aligned}
q_m(h)&=\ln\frac{W_m(0)}{W_m(h)},\\
P_m(s)&=\#\{Fh:h\text{ satisfies (221.8)},\ q_m(h)\le s\}.
\end{aligned}
\qquad (221.11)
$$

Each separate reading counts once if any continuation meets the threshold. The multiplicity of a division determines admission. The receiving count erases the number and identity of the qualifying continuations, as in [Addendum 199, §2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-199-what-does-pi-count-in-physics.md#L60-L87).

**Theorem 221.3 (Projected redistribution).** For the family (221.8)–(221.11) with $p>0$, there is a constant $K>0$ independent of $s$ such that

$$
P(s)=\lim_{m\to\infty}m^{-p/2}P_m(s)=K s^{p/2}.
\qquad (221.12)
$$

The condition $P(s+t)=P(s)+P(t)$ for all positive $s,t$ holds precisely when $p=2$. If $c>0$ as well, the complete count has exactly three independent variations.

**Proof.** By factorial cancellation, a cell with $a=|h_i|$ contributes

$$
f_m(a)=\sum_{j=1}^{a}\ln\frac{m+j}{m+1-j}
\ge\sum_{j=1}^{a}\frac{2j-1}{2m}
=\frac{a^2}{2m}.
\qquad (221.13)
$$

Indeed, $\ln(u/v)\ge(u-v)/u$ when $u\ge v>0$, and $m+j\le2m$. A bounded deficit therefore confines every $a$ to $O(\sqrt m)$. Uniformly on each such range, expansion of the logarithms gives

$$
\begin{aligned}
f_m(a)&=\frac{a^2}{m}-\frac{a^2}{2m^2}
       +O\left(\frac{a^4}{m^3}\right),\\
q_m(h)&=\frac{\sum_i h_i^2}{m}+O(m^{-1}).
\end{aligned}
\qquad (221.14)
$$

The linear terms sum the odd integers. The quadratic terms telescope, and the remaining error is bounded by a constant times $\sum_{j=1}^a j^3/m^3$. The number $d$ of cells is fixed throughout the limit.

The lattice $\Lambda=H\cap\mathbb Z^d$ spans $H$. Its image $F\Lambda$ lies in $\mathbb Z^q$ and spans $F(H)$, so it is a lattice of rank $p$. Let $B_H$ be the Euclidean unit ball in $H$. The image $F(B_H)$ is a full ellipsoid in $F(H)$.

Each image lattice point has an integer lift within a fixed distance of its shortest real lift. To see this, take any integer lift. Its difference from the shortest real lift lies in the kernel. Rational elimination supplies integer vectors spanning that kernel. Subtracting an integer combination of them reduces the difference to a bounded fundamental cell, independently of the image point.

Fix $0<\epsilon<s$. For sufficiently large $m$, every point of $F\Lambda$ in $\sqrt{m(s-\epsilon)}F(B_H)$ therefore has a lift satisfying (221.8) and (221.11). The uniform estimate (221.14) places every admitted point inside $\sqrt{m(s+\epsilon)}F(B_H)$. After division of coordinates by $\sqrt m$, the image lattice cells shrink to zero diameter. The boundary of the ellipsoid has zero $p$-dimensional volume. The limiting upper and lower counts divided by $m^{p/2}$ are bounded by the respective ellipsoid volumes divided by the volume of one cell of $F\Lambda$. Letting $\epsilon$ tend to zero proves (221.12), with $K$ the volume of $F(B_H)$ divided by that cell volume.

Setting $t=s$ in the redistribution condition gives $2^{p/2}=2$. Thus $p=2$. The converse follows by linearity. Theorem 221.1 now gives $d=4$ and $c=1$ when $c>0$. $\square$

The thresholds of independent multiplicity ratios add because those ratios multiply. Requiring their *projected counts* to be additive is an additional condition on the receiving comparison. It applies to the limit in (221.12).

## 221.7. Area and volume of the same One

In the four-answer comparison put $h=(h_0,h_1,h_2,h_3)$ in the order of §221.3. The two retained marginal deviations and the agreement deviation are

$$
x=h_0+h_1,\qquad y=h_0+h_2,\qquad z=h_0+h_3.
\qquad (221.15)
$$

These are half the changes of $R,C,D$. The two chosen binary totals change by $-x,-y$. By (221.3) every other separate total is fixed by these two, so each distinct $Fh$ counts one pair $(x,y)$. With $a=(x+y+z)/2$, inversion and (221.5) give

$$
h=(a,x-a,y-a,z-a),\qquad
\sum_i h_i^2=x^2+y^2+z^2.
\qquad (221.16)
$$

**Lemma 221.1 (Finite support).** A triple of integers occurs in (221.8) precisely when

$$
x+y+z\equiv0\pmod 2,\qquad |x|+|y|+|z|\le2m.
\qquad (221.17)
$$

**Proof.** Integrality of $a$ is the parity condition. The four inequalities $|h_i|\le m$ in (221.16) give all eight signed upper bounds on $\pm x\pm y\pm z$. Their largest left side is $|x|+|y|+|z|$. $\square$

The full finite support is the even-sum lattice in an octahedron. Its projection is the integer diamond $|x|+|y|\le2m$. If $x+y$ is odd, the bound leaves room for $z=1$. Otherwise $z=0$ suffices. At $m=1$ the three triples $(2,0,0),(0,2,0),(0,0,2)$ already isolate the three comparisons. The shorter difference $(1,1,0)$ changes two together.

Let $T_m(s)$ count the complete triples satisfying the deficit threshold. The projected lattice has one point per unit area. The full lattice has one point per two units of volume. Theorem 221.3 and (221.16) give a disk for the limiting projection and a ball for the complete count. Explicitly,

$$
\begin{aligned}
\mathcal A(s)&=\lim_{m\to\infty}\frac{P_m(s)}{m}=\pi s,\\
\mathcal V(s)&=\lim_{m\to\infty}\frac{2T_m(s)}{m^{3/2}}
=\frac{4\pi}{3}s^{3/2}.
\end{aligned}
\qquad (221.18)
$$

The factor of two corrects the parity restriction. Eliminating the threshold gives $\mathcal V=4\mathcal A^{3/2}/(3\sqrt\pi)$. Only after the projected count has been obtained define $r=\sqrt{\mathcal A/\pi}$. The limiting shell then satisfies

$$
\frac{\mathrm d}{\mathrm dr}\mathcal V(r^2)=4\pi r^2=4\mathcal A(r^2).
\qquad (221.19)
$$

This realizes the area and shell comparison of [Addendum 199, §§3–4](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-199-what-does-pi-count-in-physics.md#L115-L172) through a single catalogue of compatible divisions.

## 221.8. Distance from a count of visible answers

For a pair $A,B$ admitting completion, define $J_m(A,B)$ to be the number of distinct projected pairs $(x,y)$ having a completion with at least $W_m(B-A)$ arrangements. Each comparison uses only an ordering of integer multiplicities. The unique central maximum gives $J_m(A,A)=1$.

**Theorem 221.4 (Recovery of distance).** Let the records depend on $m$, and suppose the triple (221.15) for $B-A$, divided by $\sqrt m$, converges to $t\in\mathbb R^3$. Then

$$
\boxed{\displaystyle\lim_{m\to\infty}
\frac{J_m(A,B)-1}{m}=\pi\|t\|^2.}
\qquad (221.20)
$$

Every finite configuration in Euclidean three-space can be approximated by records in a common catalogue at each sufficiently large $m$, with this limit holding for all pairs simultaneously.

**Proof.** By (221.14) and (221.16) the moving threshold $s_m=q_m(B-A)$ converges to $\|t\|^2$. The count $J_m(A,B)$ equals $P_m(s_m)$, extending (221.11) to threshold zero. Monotonicity bounds this count between counts at fixed thresholds arbitrarily close to the limit. When the limit is zero the lower bound is one. The first limit in (221.18) is continuous, giving (221.20).

For target vectors $t_i$, round each $\sqrt m\,t_i$ to an integer triple and change one entry by one if needed for even parity. The resulting errors are bounded independently of $m$. Recover $h_i$ by (221.16) and set $A_i=E+h_i$. All entries of $h_i$ and of each difference $h_j-h_i$ are $O(\sqrt m)$. Thus every record and every pairwise completion is permitted for sufficiently large $m$. By linearity the scaled triples of the differences converge to $t_j-t_i$. $\square$

Choose one reference pair with $t_0\ne t_1$. Calibration of that separation fixes every other squared distance ratio.

$$
\lim_{m\to\infty}
\frac{J_m(A_i,A_j)-1}{J_m(A_0,A_1)-1}
=\frac{\|t_j-t_i\|^2}{\|t_1-t_0\|^2}.
\qquad (221.21)
$$

Any strictly increasing relabeling of the completion counts preserves $J_m$ exactly. Coordinates were used to establish what the count represents. Both integer counts entering the ratio are obtained by comparing multiplicities alone.

The dimension is sharp. An origin and three distinct unit coordinate vectors have squared distances one from the origin and two between the other endpoints. Polarization gives the identity matrix as their Gram matrix. These six distances require at least three dimensions. Every configuration constructed in Theorem 221.4 has limiting Gram rank at most three.

## 221.9. Finite resolution and changes of the comparison

At $s=\ln 2$ the admission test asks whether a division has at least half the central multiplicity. The comparison can be performed exactly by (221.9), since

$$
\frac{W_m(h)}{W_m(0)}
=\prod_{i=0}^3\frac{\binom{2m}{m+h_i}}{\binom{2m}{m}}.
\qquad (221.22)
$$

| $m$ | Pairs $P_m$ | Triples $T_m$ | $P_m/m$ | $2T_m/m^{3/2}$ |
|---:|---:|---:|---:|---:|
| 16 | 37 | 79 | 2.312500 | 2.468750 |
| 64 | 137 | 627 | 2.140625 | 2.449219 |
| 256 | 553 | 4,921 | 2.160156 | 2.402832 |
| 1,024 | 2,233 | 39,759 | 2.180664 | 2.426697 |
| 4,096 | 8,937 | 317,017 | 2.181885 | 2.418648 |
| Limit | — | — | 2.177586 | 2.417279 |

At fixed $x,y$, testing the permitted $z$ nearest zero suffices for the projection. The even extension of $f_m$ in (221.13) has increasing first differences. Its linear interpolation is convex. Substituting (221.16) and summing gives a convex function of $z$, even because reversal of $z$ permutes the absolute cell deviations. Its minimum on the permitted parity class occurs nearest zero. The full count retains every qualifying $z$.

The finite comparison can distinguish triples of equal squared length. The triples $(3,3,0)$ and $(4,1,1)$ both give 18. Their respective differences are $(3,0,0,-3)$ and $(3,1,-2,-2)$. At $m=3$ equation (221.22) gives $20/27$ for the ratio of the first multiplicity to the second. Rotational invariance pertains to the limiting ruler.

Three alterations isolate the hypotheses responsible for the dimension.

| Altered catalogue | Consequence |
|:---|:---|
| Omit $11$ from the four cells. | The projected exponent remains one and $c=0$. |
| Count two kinds in one cell separately while giving both identical answers to every question. | The full count now has four variations. The catalogue no longer counts distinct joint answers once. |
| Admit all eight answers of three independent binary questions. | There are seven variations, four invisible at fixed margins. The projected exponent is $3/2$. |

## 221.10. Physical identification and conclusion

A sphere can label orbital closures even when each orbit lies in a plane, as in [Addendum 209, §10](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md#L285-L312). Establishing a geometry of relative position requires identifying which distinctions between occupied places remain readable in all permitted comparisons. [Addendum 201, §12](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-201-geometry-matter-and-motion.md#L382-L392) formulates this requirement in terms of the enclosing relationships preserved or changed by occupancy.

In the present construction two equal differences admit exactly the same completing arrangements. Distinct feasible differences have disjoint sets of completions, since each arrangement gives a unique division. The numbers of completions can nevertheless agree. This distinguishes a direction of relative displacement from its magnitude.

A physical application requires an independent specification of the joint answers and their common catalogue of completions. Two routes with the same net difference must agree on all subsequent tests of relative position. Conversely, equality of every such test must leave no residual positional distinction. A closed route may retain changes in other readings. One calibrated displacement then fixes the predictions of (221.21), including comparisons with neither endpoint at the calibration origin.

Within this balanced multiplicity, additive redistribution selects two independent visible counts. The possibility of changing correspondence while preserving both supplies exactly one additional count. The three-dimensional geometry is obtained by counting the compatible divisions of the enclosing One. Its physical identification depends on whether those differences exhaust the distinctions of relative position.

## Formal verification

The Lean 4.19.0 project contains 79 public theorems and one private helper.

| Result | Lean modules |
|:---|:---|
| Separation by two binary columns, the complete square and possible additional columns | Basis, Square |
| Inversion, signed changes, inner products, tetrahedral and transfer angles | ContrastSpace |
| Groups of differences invariant under exchange and the bound on the number of classes | Selection |
| Symmetry of quadratic comparisons and the fourth-power counterexample | Reference |
| Paired completions, feasibility, parity, inversion and octahedral support | Closure |

Independent integer checks cover all 65,808 nonempty subsets of the binary catalogues with one through four questions. In the 113 cases with $p=2$ and $c>0$, all four joint answers occur in a separating pair of questions. The half-maximum counts were checked at ten sizes. The rank argument, factorial counting, asymptotic estimates, limiting geometry and physical identification are developed in the text.
