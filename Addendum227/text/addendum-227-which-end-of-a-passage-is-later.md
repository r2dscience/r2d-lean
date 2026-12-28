---
r2d_id: "addendum-227"
title: "R²D Addendum 227 — Which End of a Passage Is Later?"
subtitle: "Common orientation, opposed occurrence counts and the assignment of chronology"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 227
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

Addendum 226 establishes the agreement of strict temporal references once a common orientation is specified. Simultaneous reversal of every report and its reference preserves that agreement. The present addendum considers the additional comparison required to assign an order to two named ends of a passage. Under Postulate 5, a strictly nonreciprocal closure permits at most one order of two independently identified background counts. If only one count is known, whole counts at intermediate cuts can distinguish orders that agree on the admissibility of both endpoints. We give necessary and sufficient divisibility conditions for the two assignments and establish a bound on continuation toward a marked end. The inference uses the direction assigned by the Second Law. Its applicability and the origin of that direction are separate questions.

## 227.1. Two reversals of a temporal comparison

Let $d$ be the change of the four joint occurrence counts of [Addendum 226, §226.1](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md#L32-L63). Write $p=(T,\mathbf X)$ for its common count and three contrasts. With $q=(S,\mathbf Y)$ the report of a reference change, the two comparisons are

$$
B(p,q)=TS+\mathbf X\cdot\mathbf Y,\qquad
Q(p)=T^2-\|\mathbf X\|^2.
\qquad (227.1)
$$

Reversal of the contrasts gives $p^*=(T,-\mathbf X)$. Exchanging the two occurrences defining the change gives $-p=(-T,-\mathbf X)$. The two operations agree on the contrasts and differ on the common count.

**Proposition 227.1 (Simultaneous reversal).** The squared comparisons and all pairwise agreements of a family of reports are unchanged by reversing every passage and every reference. A strict agreement changes sign if just one member of the comparison is reversed.

**Proof.** Bilinearity gives $B(-p,-q)=B(p,q)$ and $B(-p,q)=-B(p,q)$. Since $(-p)^*=-p^*$, the equality $Q(-p)=Q(p)$ follows from $Q(p)=B(p,p^*)$. $\square$

[Definition 226.3](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md#L82-L94) selects the side $T\geq 0$. Selecting $T\leq 0$ throughout the reversed catalogue preserves every test in Proposition 227.1. The agreement of strict references within either family therefore leaves open which end of a particular passage is later.

## 227.2. The count of remaining completions

Consider the comparison of [Addendum 225, §225.1](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-225-what-counts-the-returns.md#L30-L44). The enclosing One requires two returns of a specified kind $Q$ and two complementary occurrences $C$ in four places. Each $Q$ restores the same local reading. There are $\binom42=6$ assignments to the four places. Inspect the assignment $QQCC$ from either end.

| Order of inspection | No places | One | Two | Three | Four |
|:---|---:|---:|---:|---:|---:|
| $QQCC$ | 6 | 3 | 1 | 1 | 1 |
| $CCQQ$ | 6 | 3 | 1 | 1 | 1 |

After the first two equal occurrences the remaining two places are determined in either order. In general, every additional specification restricts the family of compatible assignments by intersection. This accounts for the nonincrease of its cardinality in the direction of inspection. The choice of the first place inspected enters before the decrease can be read.

The number of compatible completions and the realized background count have different domains. A decrease of the former is insufficient to identify an increase of the latter.

## 227.3. The two readings of a representative closure

**Definition 227.1 (Named ends).** Let $A$ and $B$ identify the two ends of a passage independently of their temporal order. Let $b(A)$ and $b(B)$ be positive counts of one enclosing background in a common unit. For a representative peer closure put

$$
H=\nu_{n,a,H},\qquad L=\nu_{n,a,L},\qquad
r=\frac{H}{L}\geq 1,\qquad L>0.
\qquad (227.2)
$$

Here $H$ and $L$ are the larger and smaller occurrence counts of the two complete legs. The counts of whole closures have yet to be specified. Exchanging the names of the legs preserves $r$.

The background is the realized count for which the subordinate direction is unreadable at the receiving boundary, as specified in [Part I, Definitions 33 and 34](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L4074-L4124). For an oriented representative closure, [Part I, Postulate 5](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5101-L5144) assigns

$$
\delta_{\mathcal C}\Phi_{n+1}
=\ln\frac{b^+}{b^-}
=\ln\frac{H}{L}.
\qquad (227.3)
$$

The superscripts distinguish the count after realization from the count before realization. Sorting the leg counts gives the nonnegative quantity on the right. The identification of the two logarithmic changes supplies the directional relation on the left. In applying (227.3) to named ends we require the comparison to account for the entire change of the specified receiver.

## 227.4. Two independently established counts

**Theorem 227.1 (Assignment of order).** If $H>L$, at most one order of the named ends satisfies (227.3). If $H=L$, the two assignments succeed together precisely when $b(A)=b(B)$.

**Proof.** The two proposed orders require, respectively,

$$
\begin{aligned}
A\text{ earlier than }B &\quad\Longrightarrow\quad Lb(B)=Hb(A),\\
B\text{ earlier than }A &\quad\Longrightarrow\quad Lb(A)=Hb(B).
\end{aligned}
\qquad (227.4)
$$

Each equality suffices for the corresponding count equation. Their product, after cancellation of $b(A)b(B)>0$, gives $L^2=H^2$. Positivity implies $L=H$, in which case either equality reduces to equality of the background counts. $\square$

For $H=3$, $L=2$, the ordered pair of counts $(2,3)$ assigns $A$ to the earlier occurrence. The pair $(2,4)$ excludes both orders. This last result tests the identification of the closure, its receiver and the completeness of the accounting.

Suppose a strictly nonreciprocal passage satisfying one of the two equations in (227.4) admits a report $u$ with $Q(u)>0$ in the calibrated comparison of Addendum 226. Direct $u$ from the smaller to the larger background. By [Theorem 226.2](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md#L135-L155), the nonzero reports $p$ with $Q(p)\geq0$ and $B(p,u)>0$ share this orientation. The single assigned passage then orients the family on which the comparison is valid.

## 227.5. One known count and several cuts

**Definition 227.2 (Cumulative comparison).** Write $A_0,\ldots,A_m$ for identified cuts listed along the passage. Assume that chronology follows this list or its reverse. Attach the ratio $r_i\geq1$ to the segment between $A_{i-1}$ and $A_i$ under either assignment. Reduce each cumulative ratio to lowest terms,

$$
R_0=1,\qquad R_j=\prod_{i=1}^j r_i=\frac{u_j}{v_j},
\qquad \gcd(u_j,v_j)=1.
\qquad (227.5)
$$

Assume a fixed whole unit at every cut and put $a=b(A_0)\in\mathbb N_{>0}$. The remaining counts are unspecified. Define

$$
D=\operatorname{lcm}_{0\leq j\leq m}v_j,\qquad
U=\operatorname{lcm}_{0\leq j\leq m}u_j.
\qquad (227.6)
$$

**Theorem 227.2 (Intermediate cuts).** Under Definition 227.2, with (227.3) exhausting each segment change, the two tests are

$$
\begin{aligned}
\text{listed order is admissible}&\quad\Longleftrightarrow\quad D\mid a,\\
\text{reverse order is admissible}&\quad\Longleftrightarrow\quad U\mid a.
\end{aligned}
\qquad (227.7)
$$

**Proof.** The listed order requires $b(A_j)=aR_j$. The reduced denominator $v_j$ divides $a$ precisely when this count is whole. The simultaneous condition is $D\mid a$. In reverse order $b(A_j)=a/R_j$, interchanging the numerator and denominator conditions. Conversely, the successive ratios of the counts so obtained give the prescribed segment equations in the indicated order. $\square$

**Corollary 227.1.** Every finite list of positive rational ratios admits both orders when the count at the marked end is free and these equations are the only restrictions.

**Proof.** A common positive multiple of $D$ and $U$ satisfies both tests. $\square$

## 227.6. Exclusion by an unmeasured cut

Take $r_1=3/2$ and $r_2=4/3$. Then $R_2=2$, $D=2$ and $U=6$. The counts below are displayed in the fixed order of the named cuts, including when chronology runs from $C$ to $A$.

| $b(A)$ | $A$ earlier than $C$ | $C$ earlier than $A$ | Admissible orders |
|---:|:---|:---|:---|
| 2 | $(2,3,4)$ | $(2,4/3,1)$ | Listed |
| 3 | $(3,9/2,6)$ | $(3,2,3/2)$ | Neither |
| 6 | $(6,9,12)$ | $(6,4,3)$ | Both |

At $a=2$ both assignments give whole counts at $C$. The condition at $B$ excludes one assignment even though the count there has yet to be measured. At $a=6$ two different assignments to the unmeasured cuts are possible. Reversing a fully measured history would keep each count attached to its original cut.

A second example uses the five-switch comparison of [Addendum 164, §9](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L386-L454). For populations $i,j>0$ with $i+j=5$, the paired reference gives $(i+1)(j+1)/(ij)$. The successive splits $(2,3)$ and $(1,4)$ give $2$ and $5/2$. With $a=5$ the two lists are $(5,10,25)$ and $(5,5/2,1)$. Here again only the intermediate condition distinguishes the assignments. The identification of either factor with a realized loss requires the specified reference renewal.

## 227.7. Return of the enclosing count

**Proposition 227.2 (Reciprocity).** Under (227.3) an exact return of a common background through a finite passage is possible in the count equations if and only if every segment is reciprocal.

**Proof.** Multiplication in chronological order gives $b^+/b^-=\prod_i r_i$. Since each $r_i\geq1$, the product equals one precisely when each factor equals one. $\square$

Equality of the counts need not restore the other distinctions of the enclosing One. Conversely, when the enclosing comparison requires equality of the counts, Proposition 227.2 excludes every proposed realization with a strict factor. Local restoration of a switch does not specify what constitutes the return of its enclosure.

**Proposition 227.3 (Repeated factor).** For a fixed reduced ratio $p/q>1$, all positive whole realizations of $m$ repetitions in chronological order are

$$
b_j=k p^j q^{m-j},\qquad 0\leq j\leq m,\qquad k\in\mathbb N_{>0}.
\qquad (227.8)
$$

**Proof.** Since $p^m$ and $q^m$ are relatively prime, the last cut requires $q^m\mid b_0$. Substitution of $b_0=kq^m$ gives (227.8) at every cut. Direct substitution verifies the converse. $\square$

The ratio $3/2$ admits the passage $4,6,9$. A third repetition would require $27/2$. The passage $8,12,18,27$ admits three repetitions. For $q>1$ no fixed positive integer can supply all powers $q^m$.

## 227.8. Unbounded continuation from a marked end

**Theorem 227.3 (Orientation at a marked end).** Suppose a nested family of finite passages extends from the same named end $A$ with the same finite positive whole count $a$. Require agreement on common cuts, one chronology and (227.3) on every segment. If the number of strictly nonreciprocal segments is unbounded and a consistent assignment exists, chronology runs away from $A$.

**Proof.** Suppose chronology runs toward $A$. Reading away from $A$, every strict segment decreases the count by at least one and every reciprocal segment leaves it fixed. If $s_j$ strict segments precede cut $j$ in the list, induction gives

$$
1\leq b(A_j)\leq a-s_j.
\qquad (227.9)
$$

Thus $s_j\leq a-1$ for every cut, contrary to the assumed family. $\square$

For a factor of two, one initial count of one supports all lengths in the listed direction. In the reverse direction every finite length $m$ is possible with a choice $a=2^m$. The choice varies with $m$. For a factor of $3/2$, Proposition 227.3 excludes even the listed direction for a single finite initial count over all lengths.

The whole unit is material. If the allowed counts are arbitrary positive reals, the assignment $1,1/2,1/4,\ldots$ satisfies positivity at every finite cut in the direction of inspection.

## 227.9. Conclusion

At fixed muscle length a molecular reference may be renewed. Shortening and lengthening can succeed one another during the same series of renewals. The sign of the mechanical displacement therefore leaves the assignment of chronology open. A physical use of Theorem 227.1 requires a receiver identified independently of the proposed order. Constructing its count by summing the losses in that order would assume the conclusion.

[Addendum 53, §§25–26](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-053-terminal-nonclosure-occurs-before-cosmological-direction.md#L646-L663) distinguishes the unfinished terminal relationship from the assignment of a direction to its nonclosure. Theorem 227.3 uses a marked end, a fixed unit, unboundedly many strict comparisons and the sign of Postulate 5. The inference concerns the order compatible with those conditions. It remains to determine what restriction on continued replacement can supply a sign before (227.3) is assumed.

## Formal verification

The three Lean 4.19.0 modules contain 30 named theorems. The count equations are verified after clearing positive denominators. The two orders use the same marked count and the same cumulative ratios.

| Result | Lean modules |
|:---|:---|
| Simultaneous reversal, endpoint comparison, reciprocity and the marked-end bound | Orientation |
| Reduced ratios, divisibility at all cuts and both orders of the example | Cuts |
| Repeated factors, complete integer solutions and the fixed-start obstruction | Repetition |

The logarithmic interpretation, the strict reference result of Addendum 226 and the physical identification of an enclosing background are used in the text.
