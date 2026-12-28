---
r2d_id: "addendum-228"
title: "R²D Addendum 228 — What Must a Return Renew?"
subtitle: "Continuation of an enclosing comparison and the sign of the background change"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 228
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

A replacement can restore the occupancy of a subordinate system while changing the conditions under which another replacement is possible. We distinguish the occurrence of a further return from renewal of the same enclosing requirement. If a fixed comparison carries every viable background size into a viable size at the next cut, the count in units of the minimum required for continuation cannot decrease. Renewal of the same positive minimum selects the nonnegative sign of the logarithmic change. For finitely many types of comparison with rational factors and a common whole unit, viability at every type is equivalent to integrality of the product around every simple directed cycle. A finite switch construction distinguishes the sign required of the complete pattern from the signs of its constituent comparisons.

## 228.1. The joint count before assignment of the larger leg

[Addendum 227](../../Addendum227/text/addendum-227-which-end-of-a-passage-is-later.md) uses the sign in [Part I, Postulate 5](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5101-L5144) to infer an order when the enclosing background is independently identified. Here we retain the distinction of the ends and initially leave open which leg count is larger.

Let one realized enclosing comparison admit two exhaustive classifications of its incidences. The first gives $a$ groups of size $b$ and the second gives $c$ groups of size $b'$. Require every incidence to be counted once by each classification. For positive counts,

$$
M=ab=cb',\qquad r=\frac{b'}{b}=\frac ac.
\qquad (228.1)
$$

**Proposition 228.1 (Exchange of classifications).** The common incidence count determines the ratio in (228.1) given the two group counts. It admits reciprocal assignments under exchange of the classifications.

**Proof.** Summing the group sizes in either classification gives $M$. Division gives (228.1). Exchange interchanges $a$ with $c$ and $b$ with $b'$. $\square$

A catalogue of possible realizations need not supply a single realized comparison of this kind. Application to the Second Law requires the independent identification of $a,c$ with opposed complete-leg occurrence counts and of $b,b'$ with the corresponding realized background counts. These identifications enter in addition to Proposition 228.1.

## 228.2. Persistence with opposite changes

Arrange six incidences in three rows and two columns, one incidence at each intersection. The row reading has three groups of two. The column reading has two groups of three. Alternating the readings realizes

$$
2,\ 3,\ 2,\ 3,\ 2,\ldots
\qquad (228.2)
$$

Every incidence remains accounted for. Every finite alternation extends to another. The two logarithmic changes are $\ln(3/2)$ and $\ln(2/3)$. Neither is zero, and they sum to zero. Thus the availability of a further replacement leaves the sign of an individual change undetermined.

This example precedes the imposition of Postulate 5. Its downward comparison would be inadmissible as a complete oriented realization of that postulate at the indicated receiver. The question is which independent renewal requirement excludes it.

## 228.3. The minimum required for continuation

**Definition 228.1 (Type of a comparison).** A type $X$ specifies the enclosing requirements at a cut. These include the distinctions that must remain readable and the continuations that must remain available. Two cuts have the same type when they impose the same requirements in the stipulated comparison. The actual background size may differ.

**Definition 228.2 (Viable sizes).** Let $V(X)$ be the nonempty set of positive sizes from which the requirements of type $X$ can be sustained. In one common unit write

$$
d(X)=\inf V(X)>0.
\qquad (228.3)
$$

A step from $X$ to $Y$ of fixed factor $r>0$ preserves continuation throughout its domain when

$$
rV(X)\subseteq V(Y).
\qquad (228.4)
$$

We use *minimum requirement* for the lower threshold $d(X)$, including when viable counts approach it without attaining it. The scope of the quantifier in (228.4) is essential. The same factor must work arbitrarily close to the lower bound, including at that bound when it is attained. Availability of some step chosen separately at each size is a weaker condition. The enclosing requirement specifies the domain on which the comparison must work, as in [Addendum 186, §4](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L148-L170).

**Theorem 228.1 (Minimum for renewal).** Under Definitions 228.1 and 228.2, every step satisfying (228.4) obeys

$$
r d(X)\geq d(Y),\qquad
\frac{b'}{d(Y)}\geq\frac{b}{d(X)}
\quad\text{for }b\in V(X),\ b'=rb.
\qquad (228.5)
$$

**Proof.** For every $b\in V(X)$, $rb\geq d(Y)$. Thus $d(Y)/r$ is a lower bound for $V(X)$ and is at most $d(X)$. Multiplication by $r$ gives the first inequality. Multiplication by $b/[d(X)d(Y)]$ gives the second. $\square$

The ratio on the right measures the available count in units of the minimum needed at its own cut. In (228.2), allowing positive whole multiples of the six incidences gives the respective viable sizes $2\mathbb N_{>0}$ and $3\mathbb N_{>0}$. At the smallest realization both normalized readings equal one.

## 228.4. Selection of the sign

**Corollary 228.1 (Renewal of the minimum).** If $d(X)=d(Y)$, then $r\geq1$. In (228.1), $a\geq c$. With the physical identifications of §228.1, the entering leg has the larger count whenever the counts differ.

**Proof.** Divide the first inequality of (228.5) by the common positive minimum. Now assign $H=a$ and $L=c$. Equation (228.1) yields

$$
\ln\frac{b'}b=\ln\frac HL\geq0.
\qquad (228.6)
$$

$\square$

The ordering of the leg counts in this calculation follows the test of continuation. The comparison uses a proposed entering side and asks whether that assignment sustains the requirement. It presupposes neither the inequality $a\geq c$ nor a temporal order for the entire enclosure.

**Corollary 228.2 (Reverse comparison).** Suppose $V(X)=V(Y)=V$ and $rV\subseteq V$. Then

$$
r^{-1}V\subseteq V\quad\Longleftrightarrow\quad rV=V
\quad\Longleftrightarrow\quad r=1.
\qquad (228.7)
$$

**Proof.** Multiplication of the reverse inclusion by $r$ gives $V\subseteq rV$. Equality gives $r\inf V=\inf V$, and the infimum is positive. The factor one satisfies both inclusions. $\square$

Strict growth is therefore equivalent to proper inclusion under the same requirement. A reverse factor can still work at particular sizes. For example, doubling preserves all positive whole sizes. Halving gives a whole count precisely on even inputs.

## 228.5. The scale of a repeatable comparison

**Definition 228.3 (Pattern).** A pattern is a finite succession of admitted steps with types $X_0,\ldots,X_m$ and factors $r_1,\ldots,r_m$. Its multiplier is $R=\prod_i r_i$.

**Proposition 228.2.** If every step satisfies (228.4), then $R d(X_0)\geq d(X_m)$. If the pattern restores the initial minimum, $R\geq1$.

**Proof.** Multiply (228.5) over the steps and cancel the positive intermediate minima. $\square$

A weaker assumption suffices for the last conclusion. Suppose repetitions of the entire pattern from one finite initial size $b$ are supported above one fixed positive lower bound. Then $bR^m$ must exceed or equal that bound for every $m$. For $R<1$ a sufficiently large $m$ violates the requirement. A common finite upper bound likewise excludes $R>1$. With both bounds only $R=1$ is possible.

The sign obtained for the pattern applies to a constituent step when the corresponding renewal condition is independently established at the scale of that step. A change of minimum within the pattern can accommodate a decrease.

## 228.6. Whole counts at every admitted cut

Fix a finite directed graph of types and allowed steps. Each edge has a positive rational factor. A type contains the context needed to compose any indicated path. The requirement at $X$ is that a single starting size support every finite path from $X$ in positive whole counts. In this section there are no other restrictions on the sizes.

For a path $w$ let $u(w)/v(w)$ be its reduced multiplier, including $1/1$ for the empty path. Whenever a common viable count exists, put

$$
D(X)=\operatorname{lcm}\{v(w)\mid w\text{ begins at }X\}.
\qquad (228.8)
$$

**Theorem 228.2 (Required whole unit).** The viable sizes at $X$ are precisely the positive multiples of $D(X)$. For every admitted edge $X\to Y$ of factor $r$ from such a type, $D(Y)$ exists and

$$
k=\frac{rD(X)}{D(Y)}\in\mathbb N_{>0}.
\qquad (228.9)
$$

**Proof.** A count $b$ gives a whole size at the end of $w$ precisely when $v(w)\mid b$. Every initial part of $w$ is itself a path. A common viable size bounds the denominators by its finite set of divisors, so their least common multiple exists. Conversely, that multiple satisfies all the cut equations. Starting at $D(X)$ and taking the specified edge leaves a count supporting every path from $Y$, which proves (228.9). $\square$

For an edge with $b'=rb$, (228.9) gives the separation

$$
\ln\frac{b'}b=\ln\frac{D(Y)}{D(X)}+\ln k.
\qquad (228.10)
$$

The first change concerns the required unit. The second concerns the count in those units. The first term can be negative while the second vanishes.

## 228.7. A finite criterion for continued replacement

**Theorem 228.3 (Cycle criterion).** A viable whole starting count exists at every type if and only if every simple directed cycle has a positive integer product. A simple cycle visits no type twice before returning to its initial type.

**Proof.** A cycle of reduced product $p/q$ can be traversed $m$ times from the same initial count $b$ only if $q^m\mid b$. Admissibility for every $m$ forces $q=1$.

Conversely, delete from a path the portion between the first repeated type and its earlier occurrence. The deleted portion is a simple cycle. Repeat until the remaining path visits distinct types. Every deleted multiplier is a positive integer. After those factors are restored the resulting reduced denominator divides that of the remaining path. Finitely many paths visit distinct types, and their denominators therefore have a common finite multiple. Theorem 228.2 applies at every type. $\square$

**Proposition 228.3 (Positive lower bound).** If arbitrary real sizes at least one are allowed, the corresponding necessary and sufficient condition is that every simple cycle have product at least one.

**Proof.** A cycle of product below one eventually violates the bound. Conversely, deletion of cycles of product at least one leaves a path with product no greater than the original. The finite family of paths without repeated types, including the empty path, has a positive minimum product $\rho\leq1$. The initial size $1/\rho$ suffices for every path and every initial part. $\square$

For example, $3/2$ repeated by itself meets the lower-bound test and fails the whole-count test. The alternating pattern $3/2,4/3$ gives $2,3,4,6,8,\ldots$ in whole counts. The relevant cycle depends on which steps can follow which.

## 228.8. A complete comparison of the interior splits

Use the paired counts of [Part I, §3.6.8](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L1565-L1619) and [Addendum 164, §9](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L386-L454). At the split $(i,N-i)$ of $N\geq2$ switches define

$$
r_i=\frac{(i+1)(N-i+1)}{i(N-i)},\qquad 1\leq i<N.
\qquad (228.11)
$$

Stipulate a pattern visiting the interior splits once in increasing order of $i$. At each cut allow the ratio $r_i$ or its reciprocal. The same choice of signs is to recur on every repetition. Each comparison has its own incidence count. The background at a shared cut is common to the two adjacent comparisons.

**Theorem 228.4 (Square of the multiplier).** The assignment using all $r_i$ has multiplier $N^2$ and admits indefinite whole-count repetition from a suitable finite count. Every assignment admitting such repetition has multiplier equal to the square of a positive integer.

**Proof.** The direct product telescopes twice,

$$
\prod_{i=1}^{N-1}r_i=
\left(\prod_{i=1}^{N-1}\frac{i+1}{i}\right)
\left(\prod_{i=1}^{N-1}\frac{N-i+1}{N-i}\right)=N^2.
\qquad (228.12)
$$

Inverting exactly the factors indexed by $J$ gives

$$
R_J=\left(\frac{N}{\prod_{i\in J}r_i}\right)^2.
\qquad (228.13)
$$

A single repeatable pattern with an integral multiplier is supported by clearing its finitely many initial denominators. Each repetition then multiplies these counts by the same integer. Conversely, Theorem 228.3 requires an integer multiplier. If the square of a reduced rational is integral, its denominator is one. $\square$

## 228.9. Four and five switches

| $N$ | Factors in order | Counts at the cuts | Product |
|---:|:---|:---|---:|
| 4 | $8/3,\ 9/4,\ 8/3$ | $3,8,18,48$ | $16$ |
| 4 | $3/8,\ 9/4,\ 8/3$ | $32,12,27,72$ | $9/4$ |
| 5 | $5/2,\ 2,\ 2,\ 5/2$ | $2,5,10,20,50$ | $25$ |
| 5 | $2/5,\ 2,\ 2,\ 5/2$ | $5,2,4,8,20$ | $4$ |

For four switches, inverting one factor gives $9/4$ or $256/81$. Inverting two or more gives a product below one. Exactly one of the eight assignments survives the whole-count test. The second row completes one pattern from 32. The next pattern begins with $72,27,243/4$ and fails.

For five switches let $a$ count inversions among the two factors $5/2$ and $c$ among the two factors $2$. Equation (228.13) gives the positive square root $5^{1-a}2^{a-c}$. Integrality requires $a\leq1$ and $c\leq a$. The choices $(a,c)=(0,0),(1,0),(1,1)$ have multiplicities $1,2,4$ and products $25,4,1$, respectively. Seven of sixteen assignments survive.

In the last row each successive pattern is obtained by multiplying the displayed counts by a power of four. Its first step decreases the count on every repetition. This establishes the failure of a local sign inference from repeatability of the entire pattern.

## 228.10. The distinction required of a return

**Corollary 228.3 (Strict growth).** Suppose a fixed factor renews the same positive minimum throughout its viable domain. If the background count alone must distinguish zero returns from one, then $r>1$.

**Proof.** Corollary 228.1 gives $r\geq1$. Equality identifies the two counts. Conversely, from a known positive starting size, successive powers of one fixed $r>1$ separate all finite repetition numbers at exact resolution. $\square$

The additional condition concerns the location of the distinction. [Addendum 225, §225.2](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-225-what-counts-the-returns.md#L46-L72) permits a retained tally to depend on the entire answer available at the receiving boundary. Other distinctions can retain the tally at constant $b$. Variable factors also require a separate test of what a given final count distinguishes.

## 228.11. Conclusion

In a muscle held at fixed length the external displacement can vanish while ATP turnover continues. Restoration of molecular occupancy leaves open whether the chemical environment, the elastic reference and the conditions maintaining the imposed length have been renewed. [Addendum 164, §§8–9](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L315-L454) distinguishes these comparisons.

The common incidence count supplies a ratio. Renewal at the same positive minimum selects its sign. Requiring the background itself to distinguish the return excludes equality. Each conclusion depends on the enclosing comparison to which its hypotheses apply. The switch pattern of §228.9 specifies one test of those hypotheses. Assigning the factors to a physical closure requires an independent account of the opposed legs, the receiver and the continuations that the closure must sustain.

## Formal verification

The six Lean 4.19.0 modules contain 91 named theorems. The infimum comparison is proved for ordered maps satisfying the stated division relation. The graph results compare positive ratios by whole products, including the lower-bound test.

| Result | Lean modules |
|:---|:---|
| Joint count, minima, reverse inclusion and strictness | Requirements |
| Required units, path composition and both cycle criteria | Paths, Cycles |
| Repeated patterns and admissibility at every cut | Rounds |
| General switch products, squares and the complete four- and five-switch tests | Switches, Experiments |

Passage to logarithmic coordinates, scaling to an arbitrary real lower bound and the identification of a particular physical requirement are treated in the text.
