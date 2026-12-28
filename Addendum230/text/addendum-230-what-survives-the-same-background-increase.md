---
r2d_id: "addendum-230"
title: "R²D Addendum 230 — What Survives the Same Background Increase?"
subtitle: "Common distinctions, uniform realization and the finite multiplicity of four switches"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 230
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

Two joint tables with identical margins can preserve different distinctions of one realized multiplicity. We determine the largest common reading of the two classifications and the exact condition under which a specified answer survives. For uniform group sizes the number of common answers is bounded by the greatest common divisor of the two label counts. The sizes of the required answer classes impose a second, sharp upper bound on the possible increase. In the paired reference comparison of four switches, five joint tables realize the same 144 cases and the same group-size ratio $9/4$. They attain every possible maximum from one through four common answers. Two tables attaining the same maximum preserve different distinctions.

## 230.1. The joint realization

[Addendum 229](../../Addendum229/text/addendum-229-does-the-background-count-the-returns.md) considers the number of different tallies that can give a single final background count. Here the object of comparison is one realized multiplicity. We ask which of its distinctions can be read in either of two classifications.

**Definition 230.1 (Joint table).** Let $\Omega$ consist of $M>0$ realized cases of an enclosing comparison. Let $\pi:\Omega\to I$ and $\sigma:\Omega\to J$ be exhaustive readings with every label attained. Define

$$
m_{ij}=\big|\{\omega\in\Omega\mid
\pi(\omega)=i,\ \sigma(\omega)=j\}\big|,
\qquad H=|I|,\quad L=|J|.
\qquad (230.1)
$$

A positive entry records a realized correspondence. Several cases can have the same pair of labels. A permitted pair with no realized case has entry zero. The distinction between permission and realization will be needed in [Addendum 231](../../Addendum231/text/addendum-231-when-must-the-background-increase.md).

The enclosing relation specifies which cases count together under each reading. Labels need not identify persistent subordinate objects. In particular the two classifications can count different sets of subordinate ones within the same enclosing One, as in [Addendum 120, §3](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.md#L197-L215).

**Definition 230.2 (Common answer).** A reading with values in a set $E$ is common when functions $f:I\to E$ and $g:J\to E$ give

$$
f(\pi(\omega))=g(\sigma(\omega))
\quad\text{for every }\omega\in\Omega.
\qquad (230.2)
$$

Its size is the number of distinct values attained. A specified first answer $f$ survives if such a $g$ exists. All separately available readings must be included in the comparison before testing (230.2).

## 230.2. The finest common reading

Join row $i$ to column $j$ whenever $m_{ij}>0$. Regard row and column labels as distinct vertices even when they carry the same name. Every vertex has a neighbor.

**Theorem 230.1 (Common answers).** A first answer survives precisely when it is constant on the rows of each connected component. The largest possible number of common answers is the number of components. Every common reading is obtained by assigning a value to each component.

**Proof.** Equation (230.2) forces equality of the two answers at the ends of every edge. Successive equalities give the same value at every vertex of a component. Conversely, suppose the first answer is constant on the rows of each component. Assign to every column the common row value of its component. This is well defined because every column has a neighbor. Equation (230.2) follows. Distinct values on distinct components attain the maximum. $\square$

**Corollary 230.1.** Two tables on the same labels with the same positive entries, in the sense of the same occupied positions, preserve exactly the same answers, regardless of the weights at those positions.

**Proof.** They define the same graph. $\square$

The criterion for a particular answer can also be read one column at a time. A single column incident to two rows requiring different answers excludes survival. Increasing the weight of either entry cannot resolve that disagreement.

## 230.3. Uniform readings of the same cases

Suppose each row contains $u$ cases and each column $v$ cases, with $u,v>0$. Double counting gives

$$
M=Hu=Lv,\qquad \frac vu=\frac HL.
\qquad (230.3)
$$

The ratio depends only on the two margins. Theorem 230.1 depends only on the occupied positions. To relate the two, suppose $D$ distinct answer values survive and write $h_a,\ell_a$ for the numbers of rows and columns assigned value $a$.

**Lemma 230.1 (Balance of each answer).** For each attained $a$,

$$
uh_a=v\ell_a,\qquad
\sum_a h_a=H,\qquad \sum_a\ell_a=L.
\qquad (230.4)
$$

**Proof.** The cases giving $a$ under the first reading are exactly those giving $a$ under the second. The two sums count all the labels in their respective classifications. $\square$

**Theorem 230.2 (Restrictions imposed by surviving answers).** Write $v/u=p/q$ in lowest terms and put $g=\gcd_a h_a$. For each answer there is a positive integer $k_a$ such that

$$
h_a=p k_a,\qquad \ell_a=q k_a,\qquad
\sum_a k_a=\gcd(H,L).
\qquad (230.5)
$$

Consequently,

$$
D\leq\gcd(H,L),\qquad
\frac vu\leq g\leq\frac HD,\qquad
Dv\leq M.
\qquad (230.6)
$$

**Proof.** From (230.4), $qh_a=p\ell_a$. Coprimality gives the common multiplier in (230.5). Summation gives $H=p\sum_a k_a$ and $L=q\sum_a k_a$, proving the last identity. Each $k_a\geq1$, and $p$ divides every $h_a$. Thus $p/q\leq p\leq g$. Each $h_a$ is a positive multiple of $g$, so $Dg\leq H$. Multiply by $u$ and use (230.3). $\square$

**Corollary 230.2.** If every first label must remain distinguishable, then $v\leq u$. If $H$ and $L$ are relatively prime, every common answer is constant.

**Proof.** Apply (230.6) with $D=H$ in the first case and $\gcd(H,L)=1$ in the second. $\square$

## 230.4. The sharp bound for a prescribed answer

**Proposition 230.1 (Unrestricted regrouping).** Hold the first reading and its required answer fixed. Allow any partition of the realized cases into groups of the same positive whole size $v$ that preserves this answer. Such a partition exists precisely when

$$
v\mid ug,\qquad g=\gcd_a h_a.
\qquad (230.7)
$$

In particular the largest attainable ratio is $g$.

**Proof.** By (230.4) the integer $v$ must divide every $uh_a$, which is equivalent to (230.7). Conversely, for each $a$ divide its $uh_a$ cases into groups of size $v$. Label the groups separately and assign each its value $a$. This realizes the required reading. At $v=ug$ one can keep every first label intact by combining $g$ such labels of the same answer at a time. $\square$

For six first labels, two answers with sizes $(3,3)$ allow a threefold increase. Two answers with sizes $(1,5)$ permit no increase. In the second comparison the cases at the single first label must supply at least one entire second label. The number of required answers is identical in the two examples.

Unrestricted regrouping also admits the original classification at $v=u$. A sharp upper bound on growth by itself supplies no positive lower bound on growth.

## 230.5. The paired reference of four switches

For four labelled sites write $X_n$ for the $n$-attached class and $W(n)=|X_n|=\binom4n$. The paired comparison in [Addendum 164, §§9.2–9.3](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L386-L454) has the native counts

$$
H=W(2)^2=36,\qquad L=W(1)W(3)=16.
\qquad (230.8)
$$

Represent a first label by $(A,C)$, where $A$ is the pair of attached sites in one reference and $C$ is the pair of vacant sites in the other. The pairs may overlap. They refer to separate classifications of the four sites. A second label $(x,y)$ specifies the attached site remaining after detachment in the first reference and the vacant site remaining after attachment in the second. Require $x\in A$ and $y\in C$.

Consider first one reference. Give each pair two realized cases. The entries of the following two tables count the cases for which a specified site remains. For example, the pair $13$ leaves site 1 in one case under $U$ and in both cases under $V$.

| Pair | $U_1$ | $U_2$ | $U_3$ | $U_4$ | $V_1$ | $V_2$ | $V_3$ | $V_4$ |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $13$ | 1 | 0 | 1 | 0 | 2 | 0 | 0 | 0 |
| $12$ | 1 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |
| $24$ | 0 | 1 | 0 | 1 | 0 | 2 | 0 | 0 |
| $14$ | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 2 |
| $34$ | 0 | 0 | 1 | 1 | 0 | 0 | 1 | 1 |
| $23$ | 0 | 1 | 1 | 0 | 0 | 0 | 2 | 0 |

Each row sum is two and each column sum is three. In $U$ the row for any pair connects its two sites. In $V$, the rows $13,12,24$ connect only to sites $1,2$, while $14,34,23$ connect only to sites $3,4$. Rows $12$ and $34$ establish connectivity within their respective groups. Thus $U$ has one component and $V$ has two.

## 230.6. Five joint realizations

For $P,Q\in\{U,V\}$ define

$$
m^{PQ}_{(A,C),(x,y)}=P_{Ax}Q_{Cy}.
\qquad (230.9)
$$

The four products use independent assignments at the two references. A fifth assignment permits the first remaining site to distinguish which comparison is realized at the second,

$$
m^{*}_{(A,C),(x,y)}
=V_{Ax}\begin{cases}
V_{Cy},&x\in\{1,2\},\\
U_{Cy},&x\in\{3,4\}.
\end{cases}
\qquad (230.10)
$$

**Lemma 230.2.** All five tables have 36 rows of weight four and 16 columns of weight nine.

**Proof.** In a product table the row and column sums are $2\cdot2$ and $3\cdot3$. In (230.10) the sum over $y$ is two for either choice of the second table. Summing over $x$ gives four. At a fixed column $(x,y)$ the first site fixes the second table. Summation over $A$ and $C$ gives nine. $\square$

The common realization has

$$
M=36\cdot4=16\cdot9=144,\qquad \frac vu=\frac94.
\qquad (230.11)
$$

One may label the four cases of each row once and assign them to columns according to the table. The assignments differ while the 144 row cases remain fixed.

## 230.7. Every possible maximum

**Theorem 230.3 (Four-switch comparison).** Under the margins in Lemma 230.2, the largest common reading can have precisely one, two, three or four answers. Each possibility is realized with the membership restrictions of §230.5.

| Assignment | Rows per component | Columns per component | Maximum |
|:---|:---|:---|---:|
| $U,U$ | $36$ | $16$ | 1 |
| $V,U$ | $18,18$ | $8,8$ | 2 |
| $U,V$ | $18,18$ | $8,8$ | 2 |
| Linked, (230.10) | $9,9,18$ | $4,4,8$ | 3 |
| $V,V$ | $9,9,9,9$ | $4,4,4,4$ | 4 |

**Proof.** In a product table two rows sharing a column in one reference can be joined while keeping the other row fixed. Choose any occupied column in the fixed reference. Thus a chain in either reference lifts to a chain in the product. Conversely, every chain projects into one component of each reference. The components are precisely the pairs of components, with row and column counts given by multiplication.

In (230.10) the two first-reference components remain disjoint. Within the first, the second reference has two components. Within the second, it has one. The product argument applies within each, giving the third distinct maximum. Theorem 230.1 gives the indicated maxima, and Theorem 230.2 excludes any value above $\gcd(36,16)=4$. $\square$

The second and third rows of the table also distinguish equality in number from equality of answers. In $V,U$ the value of the first site group survives. In $U,V$ the value of the second site group survives. Since the two row coordinates vary independently, neither of these nonconstant answers is a function of the other.

## 230.8. Identification with an occurrence-count loss

The discrete curvature of the native log-multiplicity at occupancy two is

$$
2\ln W(2)-\ln W(1)-\ln W(3)=\ln(9/4).
\qquad (230.12)
$$

This identity is available before any of the five correspondences has been chosen. [Part I, §3.6.8](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L1565-L1619) and Addendum 164 distinguish the finite multiplicity ratio from its realization as an opposed occurrence-count ratio. The latter requires the paired classes to have the stipulated relative support in completed occurrences. The four and nine cases per label in (230.11) count the joint classification. They are not evidence of equal extension support per native pair across the opposed classes.

If an independent comparison identifies the leg counts in the ratio $36/16$ and the corresponding receiver counts in the ratio $9/4$, Postulate 5 assigns the same increment to all five realizations. The component calculation still distinguishes their common answers. Conversely, the component calculation alone makes no assignment of entropy production to a muscle preparation.

## 230.9. Conclusion

The enclosing multiplicity determines the correspondence admitted between the two readings. The margins of that correspondence determine the ratio of uniform group sizes. Its occupied positions determine exactly which distinctions remain available. The same increase can accompany complete loss of a specified distinction, retention of that distinction alone or retention of additional independent distinctions.

A requirement on further replacement must specify which answer is needed. To establish that the increase is necessary, one must then compare all the permitted correspondences that preserve this answer.

## Formal verification

The three Lean 4.19.0 modules contain 45 named theorems. They establish the finite maximum, the factorization of every common answer through the components and the complete range of four-switch maxima.

| Result | Lean modules |
|:---|:---|
| Chains, component labels, survival and the finest common reading | CommonAnswers |
| Balance by answer, divisibility, both upper bounds and attainable group sizes | GroupBounds |
| Pair tables, five joint constructions, exact component sizes and maxima | SwitchTables |

The unrestricted arithmetic of the group sizes is formalized separately from the test of permitted incidence in Addendum 231. The physical assignment of native multiplicities to leg counts and of group sizes to the receiving background remains an independent requirement.
