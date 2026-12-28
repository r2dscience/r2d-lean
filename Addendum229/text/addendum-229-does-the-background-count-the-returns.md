---
r2d_id: "addendum-229"
title: "R²D Addendum 229 — Does the Background Count the Returns?"
subtitle: "Exact retention, interchangeable passages and the calibration of a return count"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 229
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

The distinction of successive returns, the recovery of their accumulated number and the ordering of passages by that number impose different requirements on a receiving boundary. A hierarchy of paired returns distinguishes neighboring occurrences at constant background. Conversely, in the finite switch comparison, eight is the least fixed number of switches for which strictly increasing background counts can give the same final value after different numbers of returns. Repeated substitution of two such passages requires an unbounded number of supplementary answers even for a specified family of binary completion tests. We establish the conditions under which a uniformly finite supplementary reading suffices for exact recovery and the stronger condition under which the magnitude of the background orders all complete passages by their return counts.

## 229.1. Three counts at a receiving boundary

Fix an origin and an enclosing comparison. The comparison determines which subordinate realizations count together as one completed return. For an admitted passage $h$ write $N(h)$ for the number of these returns and $b(h)$ for the realized nondirectional background count. A further reading can count recurrences of the background itself, as in [Part III, §2.13](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-iii.md#L664-L684). The three counts refer to different classifications.

**Definition 229.1 (Recovery from the background).** The background retains the tally on a family $\mathcal H$ if a function $f$ on the attained counts satisfies $f(b(h))=N(h)$ for every $h\in\mathcal H$.

By [Proposition 225.1](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-225-what-counts-the-returns.md#L46-L72) the exact criterion is

$$
b(h)=b(g)\quad\Longrightarrow\quad N(h)=N(g)
\quad(h,g\in\mathcal H).
\qquad (229.1)
$$

Indeed, a decoder forces equality of the answers on equal inputs. Conversely, the common tally on each attained count defines the decoder. The criterion concerns every pair admitted by the enclosing comparison. A trajectory on which the count increases at each step tests only pairs on that trajectory.

## 229.2. Distinct returns at constant background

Let the enclosing comparison require pairs. One completed return occupies the first place of a pair. The next completes it. Count each complete pair as one occurrence at the next boundary and apply the same requirement there. At each level a phase of one indicates an outstanding first member. A phase of zero indicates that no member is outstanding.

Assign a reciprocal comparison to each elementary return. Each such closure restores the local mark to zero. With the initial background equal to one, (227.3) permits that value at every cut.

| Returns | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Local mark | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Four phases | 0000 | 0001 | 0010 | 0011 | 0100 | 0101 | 0110 | 0111 | 1000 |
| Background | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

The lowest phase is at the right. At the fourth return the two lowest phases are restored while the third changes. The distinction belongs to the incomplete grouping at the enclosing boundary.

**Proposition 229.1 (Finite depth).** For $n$ elementary returns the phase at level $j$ and the reading of $k$ levels are

$$
e_j(n)=\left\lfloor\frac{n}{2^j}\right\rfloor\bmod 2,\qquad
R_k(n)=\sum_{j=0}^{k-1}2^j e_j(n)=n\bmod 2^k.
\qquad (229.2)
$$

**Proof.** Division by two gives the number of complete pairs and the outstanding member. Apply the same division to the quotient at each succeeding level. After $k$ divisions the unread quotient is $\lfloor n/2^k\rfloor$. The displayed sum is the remainder. $\square$

For $\epsilon\in\{0,1\}$,

$$
\left\lfloor R_{k+1}(2n+\epsilon)/2\right\rfloor=R_k(n).
\qquad (229.3)
$$

This gives both reporting positions of [Addendum 225, §225.6](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-225-what-counts-the-returns.md#L150-L177). The first phase separates neighbors. Each finite reading identifies $n$ with $n+2^k$. Every specified pair of different finite tallies is separated at a sufficiently large finite depth. The depth required depends on the pair.

## 229.3. Equal increases with unequal numbers of returns

Now require strict increase at every elementary return. Fix the number of switches $s$. Use the positive orientation of the paired comparison of [Addendum 164, §9.2](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L386-L426) at every admitted interior split $i$,

$$
r_i=\frac{b'}b=\frac{(i+1)(s-i+1)}{i(s-i)},\qquad 1\leq i<s.
\qquad (229.4)
$$

Count one completed opposed-leg comparison at any admitted split as one return. The background unit is fixed and all its changes are accounted for by (229.4). At $s=8$ admit the following two passages and all their concatenations.

| Passage | Splits $i$ | Successive factors | Background counts | Returns |
|:---|:---|:---|:---|---:|
| $A$ | $2,1$ | $7/4,\ 16/7$ | $20,35,80$ | 2 |
| $B$ | $3,4,3$ | $8/5,\ 25/16,\ 8/5$ | $20,32,50,80$ | 3 |

All intermediate counts are whole. Both passages multiply the count by four. Starting either passage after $m$ complete passages multiplies each background count in its row by $4^m$. The same increase $\ln 4$ can therefore be realized by two or three returns at every such cut.

The comparison counts completed passages of either kind exactly at their common boundaries. It fails (229.1) for the subordinate returns. The schedule specifies comparisons of population splits. A trajectory of individual motors would require additional identifications.

## 229.4. Minimality of eight switches

Identify the equal factors at $i$ and $s-i$ and list the factors in increasing order of $i\leq s/2$. Let $x_i$ count their uses. A passage has multiplier $\prod_i r_i^{x_i}$ and tally $\sum_i x_i$.

**Theorem 229.1 (Least fixed ensemble).** Among the families (229.4) with a fixed $s$, eight is the least number of switches allowing equal multipliers and unequal tallies. At eight every difference of count vectors giving equal products is an integer multiple of $(1,1,-2,-1)$.

**Proof.** For a positive rational $r$ let $\operatorname{ord}_p(r)$ denote the exponent of $p$ in its numerator less the exponent in its denominator. The matrix with entries $\operatorname{ord}_p(r_i)$ sends the difference of two equal-product vectors to zero. Direct evaluation gives the following square submatrices, specified by their rows and columns.

| $s$ | Factors | Prime rows | Determinant |
|---:|:---|:---|---:|
| 2 | $4$ | $2$ | $2$ |
| 3 | $3$ | $3$ | $1$ |
| 4 | $8/3,\ 9/4$ | $2,3$ | $4$ |
| 5 | $5/2,\ 2$ | $2,5$ | $-1$ |
| 6 | $12/5,\ 15/8,\ 16/9$ | $2,3,5$ | $6$ |
| 7 | $7/3,\ 9/5,\ 5/3$ | $3,5,7$ | $1$ |

Each determinant is nonzero. Hence equal products give identical count vectors for $2\leq s\leq7$. At eight the columns are $16/7,7/4,8/5,25/16$. The rows for $7,5,2$ give the equations for the difference $z$,

$$
\begin{aligned}
-z_1+z_2&=0,\\
-z_3+2z_4&=0,\\
4z_1-2z_2+3z_3-4z_4&=0.
\end{aligned}
\qquad (229.5)
$$

They give $z=t(1,1,-2,-1)$ with $t\in\mathbb Z$. The two passages in §229.3 realize $t=1$ with a difference of one in the tallies. $\square$

**Corollary 229.1 (All tallies at a given endpoint).** A multiplier $4^m$ at eight switches allows exactly the tallies $2m,2m+1,\ldots,3m$ when all mixtures in §229.3 are admitted from 20.

**Proof.** Compare with $(m,m,0,0)$. Nonnegativity and (229.5) permit precisely the vectors

$$
(m-j,m-j,2j,j),\qquad 0\leq j\leq m.
\qquad (229.6)
$$

The sum is $2m+j$. Taking $j$ passages of kind $B$ among $m$ realizes the vector with whole intermediate counts. $\square$

## 229.5. A single question about completion

Let the enclosing One consist of four places, each occupied by $A$ or $B$. Require only the determination of whether exactly ten elementary returns have occurred at completion. After the first two places the background equals $20\cdot4^2=320$ in all cases. The final background is $20\cdot4^4=5120$. The entries below count the returns of the complete passage.

| Beginning | Returns so far | End with $AA$ | End with $AB$ or $BA$ | End with $BB$ |
|:---|---:|---:|---:|---:|
| $AA$ | 4 | 8 | 9 | 10 |
| $AB$ or $BA$ | 5 | 9 | 10 | 11 |
| $BB$ | 6 | 10 | 11 | 12 |

Each beginning requires a different class of ending to complete ten. The specified final answer has two values. At the midpoint at least three answers are required. This distinction is determined by the enclosing requirement on all four places, as in [Addendum 214, §§3–4](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-214-what-must-occur-together.md#L56-L84).

## 229.6. Exact size of the intermediate reading

**Theorem 229.2 (Completion test).** Suppose passages $A,B$ realize respectively $p,q$ returns, $0<p<q$, and both multiply the background by $c>0$. Admit all arrangements of $2m$ passages. To decide whether the final tally is $m(p+q)$, precisely $m+1$ distinguishable supplementary answers are necessary and sufficient at the midpoint.

**Proof.** A beginning of $m$ places containing $j$ copies of $B$ gives

$$
b=b_0c^m,\qquad N=mp+j(q-p).
\qquad (229.7)
$$

Append $j$ copies of $A$ and $m-j$ copies of $B$. With a beginning containing $h$ copies of $B$, the resulting tally differs from $m(p+q)$ by $(h-j)(q-p)$. This vanishes precisely when $h=j$. Equal midpoint readings must give the same decision for the same ending. The $m+1$ values of $j$ must therefore be separated.

Retaining $j$ suffices. For an update at each place, begin at zero and count copies of $B$ modulo $m+1$. Among the integers from zero through $2m$, only $m$ has residue $m$. This gives the decision with $m+1$ values throughout. $\square$

The question asked at the last cut need not be a request for the tally. Which endings remain compatible already distinguishes the beginnings.

## 229.7. Repeated substitution of complete passages

**Definition 229.2 (Common conditions for joining).** Let $\mathcal H$ be closed under joining complete passages. Write $F(h)=b(h)/b_0$ for a common positive initial count $b_0$. Require

$$
N(hg)=N(h)+N(g),\qquad F(hg)=F(h)F(g).
\qquad (229.8)
$$

The factor of a passage is unchanged wherever it is used. At a given background let all other available readings together take at most $K$ distinguishable values, with $K$ independent of that background and the length of the passage. Any accessible trace of intermediate counts belongs to this supplementary reading.

**Theorem 229.3 (Finite supplementary capacity).** Under Definition 229.2, exact recovery with some uniformly finite supplementary capacity is possible if and only if the background alone satisfies (229.1).

**Proof.** If (229.1) holds, one supplementary value suffices. Otherwise choose two passages with equal backgrounds and unequal tallies $p<q$. Their factors agree. Among $m$ successive copies chosen from the two, the background is constant at the final cut, while (229.7) gives $m+1$ different tallies. Take $m\geq K$. A decoder on the available answers must then identify two different tallies, a contradiction. $\square$

The argument needs only that equal final backgrounds remain interchangeable under joining at both ends. The product law of (229.8) supplies this property. Theorem 229.2 shows that no fixed capacity suffices even for its family of single completion questions as $m$ increases.

## 229.8. A phase that cannot be omitted at an arbitrary cut

Put

$$
b(n)=2^{\lfloor n/2\rfloor},\qquad Y(n)=n\bmod 2.
\qquad (229.9)
$$

The pair gives $n=2\log_2 b(n)+Y(n)$ exactly for every finite $n$. Equal background values at zero and one return become different after appending one further return to each. The same scalar reading can occupy different positions in an unfinished pair, and the two positions have different continuations.

At complete pair boundaries the multiplier is two and the scalar reading determines the number of complete pairs. At arbitrary cuts the interchangeability used in Theorem 229.3 fails. This is the role of the common conditions for joining.

## 229.9. When an exact tally requires growth

**Proposition 229.2.** Let one complete passage with a positive tally be indefinitely repeatable with a fixed multiplier $r>0$. Suppose $b_0$ is finite, the count has a fixed positive lower bound and the tally must remain exactly recoverable. If the supplementary capacity at $b_0$ is finite, then $r>1$ and the successive counts are unbounded.

**Proof.** The values $b_0r^m$ eventually violate the lower bound if $r<1$. For $r=1$ every repetition ends at $b_0$, while the positive tally gives arbitrarily many distinct multiples. The supplementary answers there are finite. Thus $r>1$, and its powers exceed every fixed bound. $\square$

[Corollary 228.3](../../Addendum228/text/addendum-228-what-must-a-return-renew.md) requires the background alone to distinguish the first return. Proposition 229.2 allows the first return to be distinguished elsewhere. It is the demand on all repetitions at a fixed finite capacity that excludes equality.

## 229.10. Ordering by the magnitude of the background

Exact recovery does not imply that larger tallies give larger backgrounds. For example, passages with elementary factors two and three permit exact tallying by summing the two exponents of the product. Two factors of three give nine. Three factors of two give eight.

**Theorem 229.4 (Common calibration).** In a nonempty family closed under joining and satisfying (229.8) with positive tallies, the condition

$$
N(h)>N(g)\quad\Longrightarrow\quad b(h)>b(g)
\qquad (229.10)
$$

holds for every pair precisely when one constant $\alpha>0$ satisfies

$$
\ln\frac{b(h)}{b_0}=\alpha N(h)
\quad\text{for all }h\in\mathcal H.
\qquad (229.11)
$$

**Proof.** Comparing a passage with two copies of itself shows that its logarithmic increment is positive. Take two passages with tallies $p,q$ and increments $u,v$. Suppose $qu>pv$. Compare $qk$ copies of the first with $pk+1$ copies of the second. The second has $q$ more returns, yet the first has the greater increment as soon as $k(qu-pv)>v$. Such a positive integer $k$ exists. Exchange the passages to exclude $qu<pv$. Hence $u/p=v/q$ for every pair. This common positive value gives (229.11), which immediately implies (229.10). $\square$

## 229.11. Conclusion

A molecular return, an ATP turnover and a complete mechanical passage give three possible units of a tally. [Addendum 164, §5](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L159-L189) considers equal chemical turnover under different counts of enclosing revolutions. Each proposed clock requires identification of its own completed comparison and a test of the calibration in (229.11).

[Part I, Postulates 5 and 6](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5101-L5196) distinguish the background increment of an oriented closure from the distinct ends of the open terminal path. Distinguishable ends do not require a distinct scalar background at every intervening return. The enclosing requirement specifies which differences must remain available. Their recovery from one scalar is a further property of the admitted correspondences.

## Formal verification

The seven Lean 4.19.0 modules contain 89 named theorems. The proof of minimality treats arbitrary factor counts by exact exponents and cancellation. The completion bound includes the successive updates of the finite reading.

| Result | Lean modules |
|:---|:---|
| Paired positions, finite resolution and the supplementary phase | Phases |
| Whole paths, least ensemble and the complete interval of possible tallies | Eight, Minimality |
| Necessary and sufficient midpoint capacity and repeated substitution | Decisions, Substitution |
| Growth and the equivalence of order with a common increment | Growth, Calibration |

The last two modules state the ordered additive laws and the Archimedean and division hypotheses used in the proofs. The interpretation of that coordinate as a logarithm and the physical identification of a switch comparison are supplied in the text.
