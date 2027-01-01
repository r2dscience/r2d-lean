---
r2d_id: "addendum-264"
title: "R²D Addendum 264 — What Makes Two Replacements Interact?"
subtitle: "The distinction a replacement must preserve"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 264
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2027-01-01"
promotion_basis: "explicit_author_authorization_2027-01-01"
date: "2027-01-01"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · January 1, 2027

**Status** Research addendum · Author-approved for canon publication

## Abstract

When I replace a realization, I must first say what I intend to keep. In [Addendum 263](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-263-geometry-before-observation.md#L123-L151), six arrangements of two marks give the same total. Four give one mark on the left. Put the two halves in the columns of a square. Only two of those four put the marks on adjacent corners. A replacement can preserve the first two answers and change the third.

An enclosing count determines which alternatives can replace one another for a specified purpose. It also tells us when the replacement of one distinction changes the relative multiplicity of another. I call this second relationship **interaction in the compatible count**.

## 264.1 One common reading

Give each of two sites the same choice. Reading 0 permits one particular direction of an enclosing occurrence. Reading 1 permits all six directions, including the particular one. Hold every other comparison fixed.

| What the enclosure counts | $00$ | $01$ | $10$ | $11$ |
|:---|---:|---:|---:|---:|
| One direction accepted by both sites | 1 | 1 | 1 | 6 |
| Two independently accepted directions | 1 | 6 | 6 | 36 |

In the first row, opening the first site adds no possibility while the second site still restricts the common direction. Once the second opens, the identical change at the first multiplies the count by six. In the second row the multiplier is six in either setting.

The local alternatives agree in every detail. **The enclosing comparison determines whether the two sites must give an answer together.**

[Part I, Axioms 5 and 6](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4431-L4483) specify which peer closures are jointly compatible and how the completed relationship is counted at the next boundary. Here we use these principles to compare the two rows. The factors in the second row multiply because the enclosure admits each joint choice once.

## 264.2 When can one realization replace another?

Let $X$ be the finite catalogue of realizations, $\pi:X\to R$ the reading carried forward and $T$ the tests the receiving boundary permits. Write $F(x,t)$ for the number of ways realization $x$ admits continuation $t$. A zero records a forbidden continuation.

**Proposition 264.1.** The reading $\pi$ alone suffices for every such count precisely when

$$
\pi(x)=\pi(y)\quad\Longrightarrow\quad
F(x,t)=F(y,t)\quad\text{for every }t\in T.
\tag{264.1}
$$

**Proof.** If a function of $\pi(x)$ and $t$ gives the answer, two identical inputs give an identical answer. Conversely, choose any representative of each realized reading and use its continuation counts. Equation (264.1) makes the choice immaterial. Unused readings can be assigned zero.

Suppose a permitted step $a$ takes $x$ to $x a$ and the test family includes the test $at$ with $F(xa,t)=F(x,at)$. Representatives that agree on all tests still agree after $a$. Repeating the argument proves the result for every finite sequence of admitted steps. $\square$

This is the criterion of [Addendum 120](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.md) and [Addendum 186](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md) applied to counts. The permitted tests belong to the enclosing classification. A test that reads a formerly unresolved orientation can change which representatives qualify.

### Two different uses of the word “same”

When two realizations give the same answer today, each belongs to the same present class. If the receiving comparison needs their future permissions, it must retain enough of their difference to answer those tests. A closed local return can be complete even when an enclosing test still distinguishes the two histories.

The two sites in §264.1 add another distinction. Within reading 0, every permitted representative can give the same response under substitution. The same can hold within reading 1. Those facts alone leave the **ratio between the two classes** free to depend on the rest of the enclosure. That ratio is what the interaction test measures.

### A three-site test

Give three sites on a path readings $x_1,x_2,x_3$. Each bit value has two native orientations. An edge with equal readings has two labels and an edge with unequal readings one. There is also a shared reading $h$. If $h=0$, admit one completion beyond the labels. If $h=1$, admit two choices per marked site. Allow all choices independently at fixed $x,h$. For $k$ marks and $m$ equal edges,

$$
W(x)=2^3 2^m(1+2^k).
\tag{264.1a}
$$

A continuation specifies a sequence of sites to flip. At each flip admit every complete record of the new reading. Interchanging orientations within a bit preserves every such continuation count. Now hold the middle bit at zero and vary the two ends.

| End readings | $00$ | $10$ | $01$ | $11$ |
|:---|---:|---:|---:|---:|
| Compatible count | 64 | 48 | 48 | 40 |

Opening the left end multiplies the count by $3/4$ when the far end is closed and by $5/6$ when it is open. The two representatives remain interchangeable. The shared reading affects the comparison between the classes.

## 264.3 What changes the relative count?

Consider binary readings at a finite set of sites. Assume each complete binary pattern has a positive number of compatible realizations. Fix all readings except $i,j$. Let $W_{ab}$ count completions at $i=a,j=b$. Define

$$
C_{ij}=\frac{W_{11}/W_{01}}{W_{10}/W_{00}}
=\frac{W_{00}W_{11}}{W_{01}W_{10}},
\qquad I_{ij}=\ln C_{ij}.
\tag{264.2}
$$

**Theorem 264.2.** Changing $j$ affects the relative count at $i$ precisely when $C_{ij}\ne1$. This condition is reciprocal. The sites passing the test in at least one background form the unique smallest set of other site readings sufficient to determine the relative count at $i$.

**Proof.** The first fraction compares the two multipliers for the change at $i$. The second is invariant under interchanging $i,j$. A detected site is necessary because a single change there can alter the answer. For sufficiency, take backgrounds agreeing at all detected sites. Change the remaining sites one at a time. Every step preserves the relative count. Positivity makes each intermediate comparison available. $\square$

[Proposition 222.1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-222-what-is-depth.md#L46-L78) gives the elementary change of correspondence at fixed separate totals. Exchange the two records $01,10$ for $00,11$. The change in the sum of their log counts is exactly $I_{ij}$. This explains why a factor belonging to just one site cancels.

### An exterior can be tested against one reference

Fix a proposed neighborhood reading $u$. Let $c_a(e)$ count completions with bit $a$ at the center and exterior $e$. The neighborhood suffices exactly when

$$
c_0(e)c_1(f)=c_1(e)c_0(f)
\quad\text{for all }e,f.
\tag{264.3}
$$

It suffices to test every exterior against one reference $r$ with $c_0(r)>0$. Multiply the two reference equalities by the opposite exterior counts and cancel $c_0(r)$. The products count pairs of records when every pair is admitted once. Equal cardinalities alone do not specify a physical exchange mechanism.

The three-site example gives $64\cdot40=2560$ and $48\cdot48=2304$. Transferring a mark between two records preserves the combined number of marks. The counts of compatible pairs differ by a factor of $10/9$. An enclosure that carried only the middle bit would lose that distinction.

When some combinations are forbidden, a zero count can itself distinguish the alternatives. One must first compare the permitted continuations. The ratio test here and in Addendum 265 is stated on a full positive table.

## 264.4 Counting shared occurrences

[Addendum 182, §§1–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-182-counting-before-the-shared-index.md#L31-L160) gives a concrete realization of the opening example. At a marked stage two of four switches are on. Write $12$ when switches 1 and 2 are on. In an admitted triple every switch must occur both on and off. The pair $(12,12)$ forces the third direction to be $34$. Reversing the second mark gives $(12,34)$ and admits all six.

Let each counted occurrence have a nonempty group $H$ of sites that must accept one common direction. A site uses the same binary test wherever it participates. Specify $m_H$ occurrences with precisely that group. Count the separate choices independently once the readings are fixed. With $U$ the open sites, a constant $B>0$ and independent site weights $a_i>0$, the result is

$$
W(U)=B\left(\prod_{i\in U}a_i\right)
\prod_{H\subseteq U}6^{m_H}.
\tag{264.4}
$$

**Theorem 264.3.** For distinct $i,j$ outside $U$, the interaction factor is

$$
C_{ij}(U)=6^{r},\qquad
r=\sum_{\{i,j\}\subseteq H\subseteq U\cup\{i,j\}}m_H .
\tag{264.5}
$$

**Proof.** Any factor missing one of the two sites occurs equally on the two sides of the comparison. A group containing both contributes a factor six exactly when every other member is open. The exponents add. $\square$

Opening all other sites counts every occurrence shared by the pair. Restricting all others counts those shared by this pair alone. A group of three can therefore produce a dependence visible only in the presence of the third reading. The equivalence of sharing and interaction here relies on this common test and the specified composition rule.

### Fixing a reading and counting both alternatives

Suppose one value of a further reading gives the four counts $(1,1,1,1)$ and the other gives $(36,216,216,1296)$. In either case $C_{ij}=1$. If the enclosure counts both alternatives, the table becomes $(37,217,217,1297)$. Now $37\cdot1297-217^2=900$. A dependence appears. To specify an interaction we must say which distinctions are fixed and which contribute to the multiplicity.

> Compare the placement of two identical Ones in one enclosure with placing one in each of two equivalent enclosures. At the two open sites of §264.1, sharing the occurrence gives six possibilities. Allowing one independent occurrence per site gives thirty-six. Identical local permissions leave this difference intact.

## 264.5 Recovering the shared occurrences

Take three sites $A,B,C$. Give $A,B$ two common occurrences, $B,C$ one, and all three together one. Set the independent factors to one. Equation (264.4) gives the following counts.

| Open sites | None | $A$ | $B$ | $C$ | $AB$ | $AC$ | $BC$ | $ABC$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $W$ | 1 | 1 | 1 | 1 | 36 | 1 | 6 | 1296 |

When $B$ is restricted, the interaction factor of $A,C$ is one. With $B$ open it becomes $1296/(36\cdot6)=6$. The extra factor of six belongs to the occurrence that requires all three. Can we reconstruct its membership from the table alone?

**Proposition 264.4.** In the model of §264.4, all group multiplicities involving at least two sites are determined by the compatible counts. Fix two members $i,j$ of the group. For a set $U$ of other sites write $k(U)=\log_6 C_{ij}(U)$. Then

$$
m_{\{i,j\}\cup U}=\sum_{T\subseteq U}(-1)^{|U|-|T|}k(T).
\tag{264.6}
$$

**Proof.** By (264.5), $k(T)$ sums $m_{\{i,j\}\cup D}$ over $D\subseteq T$. In (264.6) the term indexed by $D$ survives with coefficient one if $D=U$. Otherwise choose a site of $U$ missing from $D$. Terms with and without that site cancel in pairs. This is inclusion–exclusion. $\square$

For $A,C$, equation (264.6) gives $k(\{B\})-k(\emptyset)=1-0=1$. Using $A,B$ gives the same result, $3-2=1$. A factor belonging to a single site cancels in the comparison and cannot be separated from its independent site weight by this test.

### Sharing and immediate replacement

Suppose single marks can move directly along $AB$ and $BC$ only. The common occurrence above still connects $A$ and $C$ in the count. An allowed step tells us which reading can replace the present one immediately. The four counts tell us whether opening one end changes the multiplier for opening the other. The distinction matters whenever we use one of these relationships to describe the other.

**Conclusion.** A count can establish which changes matter together before any energy or transition rate has been assigned. Addendum 265 applies that test to a specified Ising geometry.

### Formal verification

The accompanying Lean 4.19 project proves the continuation criterion, finite iteration, the reference test and the four-switch and shared-group identities in R2D.A264. R2D.Support proves the smallest-set criterion for positive ratios on finite binary backgrounds. R2D.Inversion proves both directions of subset inversion for the integer exponents in (264.6). The logarithmic interpretation is given in the text.

[Lean companion](https://github.com/r2dscience/r2d-lean/tree/main/Addenda264-266) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/THEOREMS.md) · [Axiom audit](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/verification/axioms.log)
