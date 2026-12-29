---
r2d_id: "addendum-239"
title: "R²D Addendum 239 — Continuous Gravitational Geometry from Discrete Multiplicity"
subtitle: "How a count of whole alternatives admits arbitrarily fine comparisons"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 239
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

A doubling of the effective multiplicity of a horizon corresponds to an area increase of $4\ell_P^2\ln 2$ under the common calibration of Addendum 202. Does any smaller increase survive when a complete set of new distinctions must be admitted together? We construct ratios approaching one from above at every positive limiting radius. We then divide any fixed limiting increase into an arbitrary number of equal logarithmic increments. Both results follow by comparing whole counts before assigning an area unit.

## 239.1. One more mark

Give each of two roles eight places for signs. The reading equals the number of plus signs minus four. The numbers of assignments for readings $0,1,2,3,4$ are $70,56,28,8,1$. Negative readings have the same counts as their opposites.

At mark $j$, keep a pair if its product of counts reaches the product for $(j,0)$. At mark 2 the threshold is $28\cdot70$. The pair $(1,1)$ qualifies. The pair $(2,1)$ falls short.

![Three exact paired counts at resolution four. At mark one there are five labels. Mark two admits eight more and mark three admits sixteen more.](figures/addenda-239-241/marks.png)

Each move advanced the mark by one place. The second move admitted twice as many additional pairs as the first. In the R²D comparison the enclosing One determines which pairs qualify. Its multiplicity also depends on how many distinct assignments each qualifying pair permits. We need both counts before we can read an area.

## 239.2. The multiplicity of the receiving One

At resolution $m\ge1$ give each role $2m$ places. Put

$$
 B_m(a)=\binom{2m}{m+a},\qquad
 q_m(a)=\ln\frac{B_m(0)}{B_m(a)},\qquad |a|\le m.
 \qquad (239.1)
$$

Let $D_m(j)$ contain the ordered pairs $(a,b)$ for which $q_m(a)+q_m(b)\le q_m(j)$, and let $N_m(j)=|D_m(j)|$. This is the product test of §239.1. The third role in [Addendum 208, §6](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-208-multiplicity-before-gravitational-area.md#L180-L208) can supply the central reading, so precisely these pairs admit a completion through the stated mark.

Each retained pair now supplies a comparison of its own. Use one common set of $T$ positions covering the largest domain being compared. At positions in $D_m(j)$ admit the central assignments. At all others admit the adjacent reference assignments. Require every combination, full coverage by the enclosing realizations and one receiving identity per assignment regardless of further completions. These are the conditions of [Addendum 202, §5](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.md#L210-L258).

**Proposition 239.1.** Write $a_m=B_m(0)$ and $b_m=B_m(1)$. For $i<j$ in this comparison,

$$
 \begin{aligned}
 W_m(j)&=a_m^{N_m(j)}b_m^{T-N_m(j)},\\
 \frac{W_m(j)}{W_m(i)}
 &=\left(1+\frac1m\right)^{N_m(j)-N_m(i)} .
 \end{aligned}\qquad (239.2)
$$

**Proof.** Multiply the admitted assignment counts. In the ratio the unchanged positions cancel. Cancelling factorials gives $a_m/b_m=(m+1)/m$. $\square$

At $m=4$ the two successive ratios in the figure are $(5/4)^8$ and $(5/4)^{16}$. In general, for $m>1$ and a positive exponent $k$, the denominator in lowest terms is $m^k$ because consecutive integers are coprime. Even exact doubling is unavailable at such a finite resolution in this family.

## 239.3. A complete increment can disappear

Let $k_m$ count all the new positions between two compared marks. Write $g_m$ for the logarithm of the ratio in (239.2). Integrating $1/t$ from $1$ to $1+1/m$, and using its endpoint values, gives

$$
 \frac{k_m}{m+1}\le g_m=k_m\ln(1+1/m)\le\frac{k_m}{m}.
 \qquad (239.3)
$$

**Theorem 239.2.** For any finite $\delta\ge0$,

$$
 g_m\longrightarrow\delta
 \quad\Longleftrightarrow\quad
 \frac{k_m}{m}\longrightarrow\delta .
 \qquad (239.4)
$$

**Proof.** In one direction squeeze $g_m$ in (239.3). In the other use $g_m\le k_m/m\le(1+1/m)g_m$. Both comparisons include zero. $\square$

**Theorem 239.3.** Fix any $x>0$. Take $j_m=\lfloor x\sqrt m\rfloor$. For all sufficiently large $m$, the next mark exists and

$$
 1<\frac{W_m(j_m+1)}{W_m(j_m)}\longrightarrow 1.
 \qquad (239.5)
$$

**Proof.** The deficit $q_m(j)$ strictly increases with $j\ge0$ since $B_m(j+1)/B_m(j)=(m-j)/(m+j+1)<1$. All four axial pairs at distance $j_m+1$ enter together. Thus $k_m\ge4$.

The projected count limit in [Theorem 208.5](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-208-multiplicity-before-gravitational-area.md#L191-L208) is $N_m(j)/m\to\pi x^2$ whenever $j/\sqrt m\to x>0$. Both marks have that same normalized limit. Subtracting gives $k_m/m\to0$. Apply (239.4) and continuity of the exponential. $\square$

The comparison starts at an arbitrary positive limiting size. The conclusion survives a requirement to include every pair tied at a threshold. The change of resolution compares mathematical descriptions. It assigns no elapsed time to a mark.

## 239.4. More distinctions, a smaller ratio

Take $m$ square and $j=\sqrt m$. In every row the two counts use the same reference and the same resolution. Only after calculating the ratio do we compare rows.

| Resolution $m$ | Mark $j$ | $N_m(j)$ | New pairs $k_m$ | $W_m(j+1)/W_m(j)$ |
|---:|---:|---:|---:|---:|
| 256 | 16 | 797 | 104 | 1.499990 |
| 1,024 | 32 | 3,209 | 200 | 1.215575 |
| 4,096 | 64 | 12,853 | 420 | 1.107967 |
| 16,384 | 128 | 51,433 | 824 | 1.051578 |
| 65,536 | 256 | 205,861 | 1,604 | 1.024777 |
| 262,144 | 512 | 823,473 | 3,260 | 1.012514 |
| 1,048,576 | 1,024 | 3,294,097 | 6,428 | 1.006149 |

### An integer decision at the boundary

For $a\ge0$ compute
$$
 \frac{B_m(a)}{B_m(0)}=\prod_{i=1}^a\frac{m+1-i}{m+i}.
 \qquad (239.6)
$$
Compare two such products with the product for the threshold by cross multiplication. Include equality. For fixed $a$ the passing values of $|b|$ form an initial interval, and its last member can only decrease as $a$ increases. This permits counting without constructing the square array. Only the final column is rounded.

### A change that survives

The last row adds 6,428 whole pairs. Keeping a positive log increment $\delta$ as resolution increases instead requires $k_m/m\to\delta$. A doubling would require $k_m/m\to\ln 2$. Whether such a collection constitutes one completed replacement is a question about the receiving enclosure.

## 239.5. Subdividing a doubling

One could require an increase to remain distinguishable in the limit and discard every step in (239.5). Does this leave a least positive increase?

**Theorem 239.4.** In the full family of limiting thresholds, for $0<x<y$, the ratio of receiving multiplicities is

$$
 R(x,y)=\exp\{\pi(y^2-x^2)\}.
 \qquad (239.7)
$$

Every positive integer $r$ admits $r$ equal successive ratios with product $R(x,y)$, all within the original interval.

**Proof.** Apply (239.4) to marks tending after normalization to $x$ and $y$. For $0\le i\le r$ choose

$$
 x_i=\sqrt{x^2+\frac{i}{r}(y^2-x^2)}.
 \qquad (239.8)
$$

At each resolution use the marks $\lfloor x_i\sqrt m\rfloor$ in one common domain. The marks are distinct for all sufficiently large $m$, since the finite set of successive separations has a positive minimum. Equation (239.7) gives $R(x_i,x_{i+1})=R(x,y)^{1/r}$. $\square$

A limiting doubling can thus be compared in two steps each of ratio $\sqrt2$. Every finite count in the construction is whole. The irrational number is the limit of ratios.

### What acquires an area unit

Under the common Planck calibration and the identification in (202.20),

$$
 \Delta\mathcal A_H=4\ell_P^2\ln R(x,y).
 \qquad (239.9)
$$

The formula gives an area per doubling. A physical minimum would need a restriction on the intervening states or on the passages that connect them. Addendum 240 examines the latter possibility.

**Formal verification.** The Area module proves the finite ratio arithmetic, the rational bounds needed for limit transfer, the adjacent comparison given the common count limit, and subdivision arithmetic. The logarithm bounds, the input from 208 and the real and physical interpretations are identified separately in the proof guide.
