---
r2d_id: "addendum-224"
title: "R²D Addendum 224 — What Makes a Return a Clock?"
subtitle: "Calibration and reciprocity under recursive replacement"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 224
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

An enclosing comparison determines which completed recurrences belong to the same passage. Two representative recurrence classes admit a common relative calibration precisely when their paired counts are positive integer multiples of a single coprime pair. A finite test of repeated replacement detects a failure of this condition. For a family of clocks the corresponding test requires the product of conversions around every closed route to equal one.

The same arithmetic applies to two directed readings of a fixed passage. Two applications of a permitted change of reference, separated by an exchange of directions, compare two balanced repetitions. Preservation of an answer that distinguishes the two repetition counts whenever they differ forces the scale factors to be reciprocal. The product of the directed readings is then invariant. Whole-count comparisons with a balanced recurrence determine the square root of this product when the available references approach balance. The result separates the choice of a recurrence unit, the retention of its count and the calibration of that count against another recurrence.

## 224.1. Representative recurrences and matched passages

At a receiving boundary a complete realization may be counted once while the identities of the subordinate occurrences cease to be readable. The enclosing relationship specifies which realizations can be replaced together and which distinctions must survive the replacement. See [Part I, Appendix A.2, Axioms 4 and 5](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-i.md#L4399-L4458).

A single mark on a wheel specifies a return to a given phase. The mark occupies the same position after one turn and after five turns. Counting the turns requires a comparison within which these occurrences remain distinct. Calibration requires a further comparison between their count and the count of another recurrence.

**Definition 224.1 (Matched passage).** Let the enclosing boundary admit a nonempty family $\mathcal H$ of finite passages. A cut is an admissible beginning or end of a passage. For each $H\in\mathcal H$, let the two cuts specify matching initial and final phases within each of two representative recurrence classes $A$ and $B$. Write

$$
x_H=N_H(A),\qquad y_H=N_H(B),\qquad c_H=\frac{y_H}{x_H}.
\qquad (224.1)
$$

The comparison below requires $x_H,y_H>0$. These are whole-recurrence counts in the sense of [Part I, §3.7](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-i.md#L1651-L1708). A boundary can admit several subordinate returns during a passage in which no enclosing return is completed. Such a passage can supply a subordinate tally while failing to supply a positive count for one of the proposed references.

The identity of the matched passage precedes (224.1). An aggregate of returns from parallel molecular switches can double when the number of participating switches doubles. The number of successive returns of a representative switch can remain unchanged. [Addendum 58, §§44–47](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-058-physical-clock-calibration-occurs-before-the-hubble-rate.md#L852-L884) distinguishes these comparisons. In particular, the comparison domain cannot be recovered from the aggregate count alone.

## 224.2. Relative calibration

**Definition 224.2 (Common calibration).** Positive values $u_A,u_B$ per representative return constitute a common calibration on $\mathcal H$ if

$$
x_Hu_A=y_Hu_B\qquad(H\in\mathcal H).
\qquad (224.2)
$$

The unit in which both sides are expressed may be chosen after the comparison.

**Theorem 224.1 (Common reduced group).** The following conditions are equivalent.

1. A common calibration exists.
2. For every $H,J\in\mathcal H$, $x_Hy_J=y_Hx_J$.
3. There is a unique coprime pair of positive integers $(a,b)$ such that

$$
(x_H,y_H)=k_H(a,b),\qquad k_H\in\mathbb Z_{>0}.
\qquad (224.3)
$$

When these conditions hold, $u_A/u_B=b/a$ and $k_H=\gcd(x_H,y_H)$.

**Proof.** Equation (224.2) gives $y_H/x_H=u_A/u_B$ for every passage, proving the second condition. Divide any one pair by the greatest common divisor of its entries to obtain $(a,b)$. The second condition gives $b x_H=a y_H$. Coprimality implies $a\mid x_H$ and $b\mid y_H$. Substitution gives one common multiplier $k_H$. Reduction of any pair recovers $(a,b)$ and proves uniqueness. Conversely $u_A=1/a$ and $u_B=1/b$ satisfy (224.2). Multiplication by a common positive constant gives every other calibration. $\square$

The reduced group is an arithmetic unit. A separate physical realization of that unit requires the corresponding cuts. For example, $(4,6)$ and $(6,9)$ determine $(2,3)$ even if no admissible passage realizes $(2,3)$ individually. [Addendum 171, §4](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-171-what-counts-as-one-replacement.md#L107-L132) gives a related obstruction to subdivision.

## 224.3. A finite obstruction to additive replacement

Suppose complete passages can be joined at a matched cut and that their two counts add. Under (224.3) the numbers of reduced groups then add. A failure of proportionality can also be detected from this rule of composition.

**Theorem 224.2 (Repeated comparison).** For positive integer pairs $x=(a,b)$ and $y=(c,d)$ write $g(x)=\gcd(a,b)$. Then

$$
g(nx+y)=ng(x)+g(y)\quad\text{for every } n\ge 1
\qquad (224.4)
$$

holds if and only if $ad=bc$. For a single integer $n\ge 1$ satisfying

$$
ng(x)+g(y)>|ad-bc|,
\qquad (224.5)
$$

equality in (224.4) at that $n$ already decides the same equivalence.

**Proof.** When $ad=bc$, Theorem 224.1 supplies a common reduced group, proving additivity. Otherwise every common divisor of $na+c$ and $nb+d$ divides

$$
a(nb+d)-b(na+c)=ad-bc.
$$

Consequently $g(nx+y)\le |ad-bc|$. Condition (224.5) precludes equality. Such an $n$ exists since $g(x)>0$. $\square$

For $(1,1)$ and $(1,3)$ the first join gives $(2,4)$ and the assigned group count is two. A second copy of the first passage gives $(3,5)$. The assigned count is one, whereas additivity requires three. The second test is decisive because $3>|3-1|$. The physical application requires that the enclosing boundary admit the indicated joins.

For any finite list of positive pairs the identity used in [Addendum 223](../../Addendum223/text/addendum-223-what-is-duration.md) gives

$$
\begin{aligned}
&\left(\sum_i x_i\right)\left(\sum_i y_i\right)
-\left(\sum_i\sqrt{x_i y_i}\right)^2\\
&\qquad=\sum_{i<j}\left(\sqrt{x_i y_j}-\sqrt{x_j y_i}\right)^2.
\end{aligned}
\qquad (224.6)
$$

Each summand vanishes precisely when the corresponding rows are proportional. For two clocks, vanishing of the sum establishes one common conversion. For opposed increments of a calibrated passage, it establishes equality of the balanced endpoint interval and the accumulated segment readings. The enclosing comparison determines which of these interpretations the two columns admit.

## 224.4. Compatibility of several clocks

Let a matched passage identify $m$ returns of class $i$ with $n$ returns of class $j$. The required conversion is $c_{ij}=n/m=u_i/u_j$. If there are several comparisons for one pair, first require agreement by Theorem 224.1. Each comparison traversed in reverse has conversion $c_{ji}=1/c_{ij}$.

**Theorem 224.3 (Consistency of conversion).** A complete table of positive conversions admits common values $u_i>0$ if and only if

$$
c_{ij}c_{jk}=c_{ik}\qquad\text{for every }i,j,k.
\qquad (224.7)
$$

For a partial table with inverse comparisons, the corresponding condition is that the product of conversions around each finite closed route equal one. The values are unique up to a common positive factor on each connected component.

**Proof.** Substitution of $u_i/u_j$ gives (224.7) and cancels every factor on a closed route. Conversely fix a reference $o$ in a component and assign $u_o=1$. Put $u_i$ equal to the product along any route from $i$ to $o$. Two routes followed in opposite senses form a closed route, so the product is independent of the choice. Prefixing a route with the edge from $i$ to $j$ gives $u_i=c_{ij}u_j$. For the complete table the direct assignment $u_i=c_{io}$ suffices by (224.7). Choice of $u_o$ fixes all values in the component. $\square$

Suppose one return of $A$ counts with one of $B$, one of $B$ with one of $C$, and one of $A$ with two of $C$. All three comparisons have exact inverses. Their composition identifies one return of $C$ with two. More generally, a route of product $m/n\ne 1$ identifies $kn$ with $km$ returns of a single class whenever the intermediate substitutions and a common repetition $k$ clearing their denominators are admitted.

## 224.5. Directed readings of a common passage

A change of reference preserves the subject of the comparison. A change of recursive boundary can change the identity of that subject. The distinction is made in [Addendum 163, §6](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.md#L242-L257). Assume the enclosing comparison supplies two directed readings $p,q$ in common units and permits their separate identification.

**Proposition 224.1 (Additive representation).** An additive bijection of $\mathbb Q_{\ge 0}^2$ that preserves the names of the two directions has the form

$$
F(p,q)=(\alpha p,\beta q),\qquad \alpha,\beta\in\mathbb Q_{>0}.
\qquad (224.8)
$$

**Proof.** A nonzero pair lies on an axis precisely when every decomposition into two nonzero summands has proportional summands. A pair with two positive entries can be decomposed along the two axes. Proportionality of nonzero rational pairs is equivalent to equality of some positive integer multiples. The inverse of an additive bijection is additive. Both maps preserve this test. The axes must therefore be permuted, and preservation of their names fixes each axis. The images of the two unit pairs determine all positive integer multiples and all rational subdivisions, giving (224.8). $\square$

On $\mathbb Z_{\ge 0}^2$ the only indecomposable nonzero elements are the unit pairs. An additive bijection of the entire integer domain must permute them. Nontrivial rational factors can instead act on selected groups of whole counts. The following proof requires only two applications at integral arguments.

## 224.6. Exchange of the two directions

Write $S(p,q)=(q,p)$. A balanced report $(n,n)$ represents $n$ repetitions of the same balanced unit. An answer $C(p,q)$ may be any retained label. The relevant condition on this label is its ability to distinguish the balanced counts used in the comparison.

**Theorem 224.4 (Finite exchange).** Let $\alpha=a/b$ and $\beta=c/d$ with positive integer numerators and denominators. Suppose the enclosure admits the following three operations, each preserving $C$.

$$
(bd,bd)\xrightarrow{F}(ad,bc)\xrightarrow{S}(bc,ad)
\xrightarrow{F}(ac,ac).
\qquad (224.9)
$$

If the retained answer satisfies

$$
C(bd,bd)=C(ac,ac)\ \Longrightarrow\ bd=ac,
\qquad (224.10)
$$

then

$$
\boxed{\alpha\beta=1,\qquad (\alpha p)(\beta q)=pq.}
\qquad (224.11)
$$

Conversely, for reciprocal factors the answer $C(p,q)=pq$ survives both operations and distinguishes all positive balanced repetitions.

**Proof.** The endpoints in (224.9) give identical retained answers. Equation (224.10) gives $bd=ac$, proving (224.11). Conversely, multiplication is symmetric and (224.11) preserves the product. On balanced reports the product is $n^2$, strictly increasing for positive integers. $\square$

The distinguishing property must be established independently of the proposed reference change. Exact retention on all balanced counts suffices. A finite range containing both test counts also suffices. Distinguishing one repetition from every larger count can still leave two larger counts identified. [Addendum 225](../../Addendum225/text/addendum-225-what-counts-the-returns.md) derives a sufficient range from the permitted comparison of unfinished groups.

In the representation (224.8), equation (224.11) gives $SFS=F^{-1}$ wherever the operations are defined, as in [Addendum 163, §5](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.md#L165-L221). Existence of an inverse alone allows the change $(p,q)\mapsto(2p,q)$.

Two examples separate the assumptions. The answer $pq\bmod 2$ survives exchange and $(p,q)\mapsto(3p,q)$ but identifies one balanced repetition with three. The answer $p^2q$ distinguishes every positive balanced repetition and survives $(p,q)\mapsto(2p,q/4)$ on the admitted integers. Exchange can change this answer. The two products of factors are respectively $3$ and $1/2$.

## 224.7. The common arithmetic of the two comparisons

For two clock rows $(a,b)$ and $(d,c)$ the calibration test and the exchange test on the corresponding four entries have the same arithmetic.

$$
\frac ab=\frac dc
\quad\Longleftrightarrow\quad ac=bd
\quad\Longleftrightarrow\quad
\frac ab\frac cd=1.
\qquad (224.12)
$$

For $(2,3)$ and $(4,6)$ the product is $(2/3)(6/4)=1$. For $(2,3)$ and $(3,2)$ the product is $4/9$. On matching six returns of the second clock, the latter rows assign four and nine returns to the first. With factors $2/3$ and $2/3$, the exchange in (224.9) likewise identifies $(9,9)$ with $(4,4)$. The equivalence in (224.12) concerns the count relations. The assignment of physical records to those relations requires a common enclosing comparison.

**Theorem 224.5 (Independent calibration).** Let $A_{ij},B_{ij}>0$ be the raw factors taking two directed readings from reference $i$ to reference $j$. Suppose both readings use the clock unit of their respective reference. Positive clock values consistent with an independently measured complete conversion table and reciprocal factors in common units exist precisely when

$$
c_{ij}c_{jk}=c_{ik},\qquad A_{ij}B_{ij}=c_{ij}^2.
\qquad (224.13)
$$

**Proof.** The first condition is Theorem 224.3. The first reading changes from $p u_i$ to $A_{ij}p u_j$, giving adjusted factor $A_{ij}/c_{ij}$. The second gives $B_{ij}/c_{ij}$. Their product equals one exactly under the second condition. Conversely the first condition supplies the units and the second makes the adjusted factors reciprocal. $\square$

For two and three representative returns on a common calibration passage, $c_{ij}=3/2$.

| $A_{ij}$ | $B_{ij}$ | $\alpha$ | $\beta$ | $\alpha\beta$ |
|---:|---:|---:|---:|---:|
| $3$ | $3/4$ | $2$ | $1/2$ | $1$ |
| $3$ | $1$ | $2$ | $2/3$ | $4/3$ |
| $2$ | $1/2$ | $4/3$ | $1/3$ | $4/9$ |

The last row gives reciprocal raw factors. It fails the independently calibrated comparison. Defining $c_{ij}$ by $\sqrt{A_{ij}B_{ij}}$ would remove this test. Composition of the reference maps along different routes additionally requires separate composition of each directed factor.

## 224.8. The balanced reading of an invariant product

Let $(p,q)$ be a uniform passage in positive whole counts. Normalize a balanced unit $(1,1)$ to one. For a proposed positive fraction $n/m$, compare $m$ copies of the passage with $n$ balanced units. Permit a common repetition $k$ to clear denominators.

**Definition 224.3 (Lower and upper comparisons).** A lower comparison succeeds if an admitted reciprocal representation of $(kmp,kmq)$ reaches at least $kn$ in each coordinate for some positive integer $k$. An upper comparison succeeds if such a representation reaches at most $kn$ in each coordinate. The standard $(kn,kn)$ remains fixed in both comparisons.

**Theorem 224.6 (Whole-count bounds).** If all positive rational reciprocal regroupings with integral inputs and outputs are admitted, then

$$
\begin{aligned}
\text{lower comparison succeeds}&\iff n^2\le m^2pq,\\
\text{upper comparison succeeds}&\iff m^2pq\le n^2.
\end{aligned}
\qquad (224.14)
$$

**Proof.** Multiplication of the two coordinate inequalities and cancellation of $k^2$ give necessity by (224.11). Conversely choose $k=n$. Apply factors $n/(mp)$ and $mp/n$ to the repeated passage. The resulting passage and standard are $(n^2,m^2pq)$ and $(n^2,n^2)$. Comparison of the second entries gives both converses. $\square$

An invariant reading $D$ normalized on the balanced unit, homogeneous under whole repetition and increasing in the coordinatewise order, must satisfy $mD(p,q)\ge n$ for each lower comparison and $mD(p,q)\le n$ for each upper comparison. The rational bounds determine the unique real value

$$
D(p,q)=\sqrt{pq}.
\qquad (224.15)
$$

The square root satisfies all three requirements. At $(2,1)$ the fractions $7/5$ and $3/2$ compare $49$ with $50$ and $9$ with $8$. Further whole-count comparisons give $1.414<D(2,1)<1.415$. Each bound requires a finite test. Their common limit expresses the product in units of a balanced recurrence, in the order established in [Addendum 35, §10](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.md#L372-L405).

## 224.9. Restricted reference changes

Let $G$ be a multiplicative subgroup of the positive rationals. Admit the representations $(p/r,rq)$ for $r\in G$, with common repetitions sufficient to clear the denominators. Define

$$
\begin{aligned}
L_G&=\sup_{r\in G}\min(p/r,rq),\\
U_G&=\inf_{r\in G}\max(p/r,rq).
\end{aligned}
\qquad (224.16)
$$

**Theorem 224.7 (Approach to balance).** Write $r_*=\sqrt{p/q}$ and $\delta=\inf_{r\in G}|\ln r-\ln r_*|$. Then

$$
L_G=\sqrt{pq}\,e^{-\delta},\qquad U_G=\sqrt{pq}\,e^\delta.
\qquad (224.17)
$$

The two bounds coincide precisely when the available references approach $r_*$ arbitrarily closely.

**Proof.** The entries at $r$ are $\sqrt{pq}$ times $r_*/r$ and $r/r_*$. Their smaller multiplier equals $\exp(-|\ln r-\ln r_*|)$ and their larger multiplier is its reciprocal. Taking the indicated bounds gives (224.17). $\square$

For all positive integer pairs, coincidence of the bounds is equivalent to density of $G$ in the positive reals. Indeed, the pairs $(a^2,b^2)$ already require approximation of every positive rational $a/b$. The factors two and three generate such a group if the comparison admits arbitrary finite repetitions and inverses. The ratio $\ln 3/\ln 2$ is irrational by unique factorization. Among the fractional parts of its first $N+1$ multiples, starting at zero, two lie in the same one of $N$ equal subdivisions. Their difference yields a nonzero integer combination of $\ln 2$ and $\ln 3$ with magnitude less than $(\ln 2)/N$. Integer multiples of these steps approximate every logarithmic setting.

For $G=\{2^j:j\in\mathbb Z\}$ the bounds at $(2,1)$ are one and two. A second admissible reading is

$$
D_2(p,q)=\min_{j\in\mathbb Z}\frac{2^{-j}p+2^jq}{2}.
\qquad (224.18)
$$

The expression grows without bound in both tails. Exchange reverses the index and a permitted reference change translates it. Common scaling multiplies the minimum by that scale, giving additivity along a fixed ratio. The reading is increasing in each coordinate and satisfies $D_2(t,t)=t$ by the arithmetic and geometric mean inequality with equality at $j=0$. Yet $D_2(2,1)=3/2$ at $j=0,1$. At fixed product nine, the minimum for $(9,1)$ occurs at $j=2$, giving $D_2(9,1)=25/8$, whereas $D_2(3,3)=3$. Under these restricted changes of reference the invariant product alone does not determine the calibrated reading.

## 224.10. Conclusion

The enclosing One determines the representative recurrence, the matched cuts and the admissible substitutions. A common conversion requires proportional counts over the admitted passages. Reciprocity follows when the same reference change and the exchange of directions preserve the distinction between the balanced repetition counts actually compared. The two conditions have a common expression in four whole counts.

An enclosing comparison that permits sufficiently close approach to balance fixes the magnitude of a uniform passage relative to a balanced recurrence. The common physical unit remains free. The retention needed to distinguish successive realizations of that unit is a separate property of the enclosing comparison.

## Formal verification

The accompanying Lean 4.19.0 project contains 101 named theorems. Positive rational comparisons are represented by pairs of integers with denominators cleared.

| Result | Lean modules |
|:---|:---|
| Reduced groups, common weights and the finite obstruction to additive replacement | Primitive |
| Complete conversion tables, consistency and uniqueness up to scale | Rates |
| Exchange, product preservation, converse and failures of the hypotheses | Mirror |
| Equivalence of the clock, exchange and repeated comparison tests | Correspondence |
| Joint calibration of the two raw factors and numerical examples | Joint |
| Rational lower and upper tests and bounds on the square root of two | Bracket |

The extensions to partial conversion tables, the representation of additive bijections, approximation by groups of references, the sparse comparison and the real limits are established in the text. Application to a physical clock requires identification of the representative returns, the available cuts and the common calibration.
