---
r2d_id: "addendum-232"
title: "R²D Addendum 232 — What Must a Fixed Area Distinguish?"
subtitle: "Complementary completion, background growth and cosmological area"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 232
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

A further occurrence can complete one enclosing relationship and leave another incomplete. We determine which differences between the two beginnings must remain distinguishable at an intervening cut. In the restricted renewal of Addendum 231 the background doubles at each return. Four fixed marks, together with the renewed label, suffice for every subsequent comparison of the original kind. For each $m\geq1$ we construct $2^m$ distinct beginnings with the same sequence of background counts, the same present label and mark, and the same numbers of continuations giving each future reading. A single requirement of complementary completion distinguishes all $2^m$ beginnings. If one selected position must supply this distinction, the least number of positions is $2^m$. If every binary assignment to the positions is admitted, the least number is $m$. We give a sufficient condition under which every fixed area eventually fails and examine its applicability to cosmological expansion.

## 232.1. Two beginnings of the same enclosing One

In the eight-switch comparison of [Addendum 229, §229.3](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-229-does-the-background-count-the-returns.md#L77-L96), passage $A$ consists of two returns and passage $B$ of three. Each passage multiplies the background count by four. Starting from twenty, the successive counts are $20,35,80$ and $20,32,50,80$, respectively.

Let the enclosing One require exactly five returns in two passages. Supply the same second passage in both cases.

| First passage | Background at the cut | Second passage | Total returns | Complete |
|:---|---:|:---:|---:|:---:|
| $A$ | $80$ | $A$ | $2+2=4$ | No |
| $B$ | $80$ | $A$ | $3+2=5$ | Yes |

A further $A$ completes the beginning $B$. The beginning $A$ requires a further $B$. The enclosing comparison can dispense with the identities of all eight switches. It must retain the distinction between the two beginnings because they admit different completions.

Suppose the area assigned to the intermediate count is $\mathcal A=F(b)$. Both beginnings then give $F(80)$, whatever the function $F$. An independent record of the intermediate counts within each passage would distinguish the two beginnings. We shall construct a comparison in which even the full sequence of background counts leaves the required distinction unresolved.

## 232.2. The distinction required at a cut

Let $\mathcal H$ be a finite nonempty family of beginnings admitted by an enclosing comparison. Let $Z$ be the family of proposed endings. The enclosing requirement specifies the answer $P(h,z)$ for $h\in\mathcal H$ and $z\in Z$. The answer may indicate whether the ending completes the beginning, or it may count the ways in which the completion can occur. An excluded ending can be assigned a separate answer.

**Definition 232.1 (Continuation profile).** The profile of $h$ is the row $P_h$ given by $P_h(z)=P(h,z)$. A reading $R$ at the cut is sufficient if the answer to every proposed ending can be recovered from $R(h)$ and the ending.

This is the comparison of [Addendum 186, §§2 and 4](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L77-L103), with [multiplicity included](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L148-L171) whenever the receiving boundary distinguishes it. The enclosing relationship specifies the proposed endings and the answers before the sufficiency of a particular reading is tested.

**Proposition 232.1 (Recovery).** A reading $R$ is sufficient precisely when

$$
R(h)=R(k)\quad\Longrightarrow\quad P_h=P_k
\qquad(h,k\in\mathcal H).
\qquad (232.1)
$$

For any function $F$ on the attained readings, the pair $(R,F(R))$ is sufficient precisely when $R$ is sufficient.

**Proof.** If the answer is recovered by a function of the reading and the ending, equal readings give equal answers to every ending. Conversely, assign to each attained reading the row of any beginning giving that reading. Equation (232.1) makes the assignment independent of the choice. Evaluation of the assigned row at $z$ gives the answer. Finally, equality of two pairs $(R,F(R))$ is equivalent to equality of their first entries. $\square$

The proposition applies when $R$ is the entire sequence of background counts. It also distinguishes two uses of area. The magnitude of an area may be the reading supplied. Alternatively, several distinguishable arrangements may be admitted at one and the same area.

## 232.3. Renewal at a fixed number of marks

Use the restricted comparison of [Addendum 231, §§2 and 6](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-231-when-must-the-background-increase.md#L45-L72) and its [renewal (231.7)](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-231-when-must-the-background-increase.md#L136-L165). At cut $t$ the domain is

$$
\Omega_t=\{0,1\}^3\times\{0,1\}^t,
\qquad h=(s,i,j,w).
\qquad (232.2)
$$

Here $w$ is a word of length $t$. The first label is $y=(s,i)$. The required answer $d=s\oplus i$ distinguishes disagreement from agreement. The permitted second readings are $(i,j)$ and $d$. Changing $s$ at fixed $(i,j,w)$ reverses $d$. Only the second reading $d$ supplies the answer in every case.

Each first label has $b_t=2^{t+1}$ cases. Each value of $d$ has $2b_t$ cases. If both values of a fresh binary mark $u$ are supplied for each case, the correspondence

$$
((s,i,j,w),u)\longmapsto(s\oplus i,u,j,wi)
\qquad (232.3)
$$

restores the four first labels with $b_{t+1}=2b_t$ cases each. The final digit of $wi$ recovers $i$. Together with $d$ it recovers $s$. Removal of that digit recovers $w$, and the other two entries give $u$ and $j$. Thus (232.3) is a bijection from the extended domain onto $\Omega_{t+1}$.

As in [Addendum 231, §231.3](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-231-when-must-the-background-increase.md#L73-L99), the physical use of $b_t$ requires identification of the group sizes with the receiving background counts. We use that identification in the finite comparison. The total $4b_t$ counts realized cases at the renewed cut. The index $t$ counts renewals from the specified origin.

Consider a further reading of the same cases by four marks $x=(i,j)$. The pair $(y,x)$ determines $(s,i,j)$. This pair is compared at the enclosing cut. The restricted second reading in (232.3) has no separate access to $j$ when it reads $d$. If $(d,j)$ is admitted as a second reading, it supplies the answer with $b_t$ cases per label and the increase ceases to be necessary.

## 232.4. All subsequent readings of the four marks

Write $q(h)=(s,i,j)$. Given a finite word $v$ of fresh digits, let $T(h,v)$ record the successive triples and supplied digits, including the initial and final triples. This record determines all the corresponding first labels, marks and disagreements.

**Theorem 232.1 (Sufficiency under repeated renewal).** If $h,k\in\Omega_t$ give the same $q$, then

$$
T(h,v)=T(k,v)\qquad\text{for every finite }v.
\qquad (232.4)
$$

For every finite family of proposed input words, counted with their repetitions, the numbers giving each subsequent report are equal for $h$ and $k$.

**Proof.** The next triple is $(s\oplus i,u,j)$. Equal triples give equal successors for either common value of $u$. Induction on the length of $v$ gives (232.4). Pairing each supplied word with itself preserves its report, including the reports at all intervening cuts. Summing over the words giving a specified report proves the count assertion. $\square$

The background determines the return number in this comparison because $t\mapsto 2^{t+1}$ is strictly increasing. The first label and the four marks suffice for all the tests of Theorem 232.1. These facts place no bound on the length of the retained word. At a fixed triple the number of cases is $2^t$.

## 232.5. Distinct beginnings with an identical background history

Begin at $(0,0,0,\varnothing)$, where $\varnothing$ denotes the empty word. Supply the two indicated sequences of fresh digits. In each row the background is evaluated on the entire renewed domain at each cut.

| Supplied digits | Background counts | Final triple | Retained word |
|:---:|:---:|:---:|:---:|
| $000$ | $2,4,8,16$ | $000$ | $000$ |
| $110$ | $2,4,8,16$ | $000$ | $011$ |

The intermediate triples of these two passages differ. Their final triples agree. By Theorem 232.1, no further sequence of renewals of the specified kind can distinguish the two retained words from the resulting triples.

**Theorem 232.2 (Common end).** For each $m\geq 0$ there is a family of $2^m$ distinct cases reached from the same origin at cut $m+2$, with identical background histories, identical final triples and identical subsequent reports for each common input word.

**Proof.** Let $p$ be any word of length $m$. Write $e(p)$ for the sum of its digits modulo two. Supply the word $p$, then the digit $e(p)$, then zero. Denote the resulting case by $H(p)$. At each step the preceding $i$ is added to $s$ modulo two and appended to $w$. The initial $i$ is zero. The sum contributed by the digits of $p$ is canceled by $e(p)$. The last zero fixes the final $i$. Hence

$$
H(p)=(0,0,0,\,0\,p\,e(p)),\qquad b_{m+2}=8\cdot 2^m.
\qquad (232.5)
$$

Removing the first and last digits of the retained word recovers $p$. The $2^m$ choices therefore give distinct cases. The sequence $(b_0,\ldots,b_{m+2})$ is common to them all. Theorem 232.1 applies to every pair. $\square$

The family in (232.5) is a specified part of the full domain. Its members retain distinct correspondences within the enclosing One. The next comparison determines whether those correspondences have to be distinguished.

## 232.6. A single requirement of complementary completion

Let the enclosing relationship require that every digit in an opening $p$ be paired with its opposite in a proposed ending $z$ of the same length. Put $\bar p=(1-p_1,\ldots,1-p_m)$. At the end of the complete comparison the only answer required is

$$
P(H(p),z)=
\begin{cases}
1,&z=\bar p,\\
0,&z\ne\bar p.
\end{cases}
\qquad (232.6)
$$

This requirement is specified before the opening is realized. Both outcomes of the test are admitted. The comparison is applied to the cases of (232.5) at the common cut. It supplies no additional reading to the restricted second comparison of §232.3.

For $m=2$ the rows of (232.6) are

| Opening | Ending $00$ | Ending $01$ | Ending $10$ | Ending $11$ |
|:---:|:---:|:---:|:---:|:---:|
| $00$ | $0$ | $0$ | $0$ | $1$ |
| $01$ | $0$ | $0$ | $1$ | $0$ |
| $10$ | $0$ | $1$ | $0$ | $0$ |
| $11$ | $1$ | $0$ | $0$ | $0$ |

**Theorem 232.3 (Intermediate distinction).** Exactly $2^m$ distinguishable readings at the common cut are necessary and sufficient to answer (232.6) for all proposed endings.

**Proof.** The ending $\bar p$ completes $p$ and fails to complete every other opening. All $2^m$ rows are therefore different. Proposition 232.1 requires a separate reading for each row. The word $p$ recovered in (232.5) supplies such a reading. $\square$

**Corollary 232.1.** For $m\geq1$ the present triple, the entire sequence of background counts and any function of that sequence are jointly insufficient for (232.6). If the enclosing comparison can read the retained word separately, the four marks of §232.3 may remain unchanged.

**Proof.** The proposed joint reading is constant on the family by Theorem 232.2. Theorem 232.3 requires at least two values. Reading the retained word gives the opening without a further distinction of the marks. $\square$

The last assertion allows the number of retained words to grow. A bound on the area assigned to the four marks supplies no bound on this separate record unless the enclosing relationship imposes one.

## 232.7. What the spatial comparison must supply

Fix a value $r$ of all other readings available at the cut. Include any earlier records that can be consulted over the course of the comparison. Let $\mathcal H_r$ consist of the beginnings giving $r$. Put

$$
D(r)=\big|\{P_h:h\in\mathcal H_r\}\big|.
\qquad (232.7)
$$

Let $K(r)$ count the distinguishable spatial reports available at the stated area and resolution when the other readings have value $r$. A report may specify a position or an entire permitted configuration. Its identity is determined by the enclosing comparison.

**Theorem 232.4 (Capacity at fixed remaining readings).** A necessary condition for the proposed spatial reading to suffice is

$$
D(r)\leq K(r)\qquad\text{for every attained }r.
\qquad (232.8)
$$

If every assignment of spatial reports to the distinct rows at each $r$ is permitted and the assignments can be realized together, this condition is sufficient.

**Proof.** Two different rows at a common $r$ require different spatial reports by (232.1). Conversely, for each $r$ assign a different available report to each row. The pair consisting of $r$ and the assigned report recovers that row. Its entry at the proposed ending gives the answer. $\square$

If the same $K$ reports are available at every $r$ under the stated permissions, the least sufficient $K$ is $\max_r D(r)$. If the assignment is already specified, (232.1) tests that assignment. Four available reports can fail if two different rows must share one report.

For the common readings of Theorem 232.2, equation (232.6) gives $D(r)=2^m$. If the retained word is independently available, $D(r)=1$ at each attained $r$. The background and the requirement on the completed comparison are the same in both cases.

More generally, if each of $c$ supplementary readings can be paired with each of $K$ spatial reports, at most $Kc$ different rows can be distinguished. For (232.6) the inequality $2^m\leq Kc$ is sharp when the assignment of pairs to openings is free. Assigning each opening a different pair attains it.

## 232.8. Two area requirements for the same openings

Let a shell admit $n$ positions, each of area $\sigma>0$ in a common calibration. Write $\mathcal A=\sigma n$. Require the spatial report alone to distinguish the $2^m$ rows of (232.6) after the remaining readings have been fixed as in Theorem 232.2. Take $m\geq1$.

**Proposition 232.2 (Two spatial readings).** If the report consists of one selected position, the least number of positions is $2^m$. If the report consists of a binary assignment to the positions and every joint assignment is admitted, the least number of positions is $m$.

**Proof.** A single selection supplies $n$ reports. A complete binary assignment supplies $2^n$. Thus (232.8) requires $2^m\leq n$ in the first comparison and $2^m\leq2^n$ in the second. Assigning one position to each opening attains the first bound. Assigning the $m$ digits of the opening to $m$ positions attains the second. $\square$

| Spatial report | Available reports | Least positions | Least area |
|:---|---:|---:|---:|
| One selected position | $n$ | $2^m$ | $\sigma 2^m$ |
| Complete binary assignment | $2^n$ | $m$ | $\sigma m$ |

With four positions the first failures occur at $m=3$ and $m=5$, respectively. The separate availability of both digits at each position would not establish joint availability of all $2^n$ patterns. This is the distinction between marginal and complete coverage in [Addendum 202, §202.4](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.md#L181-L208).

Putting $b=b_{m+2}$ in (232.5), the two minimum areas are

$$
\mathcal A_{\rm position}=\frac{\sigma b}{8},
\qquad
\mathcal A_{\rm pattern}=\sigma\log_2(b/8).
\qquad (232.9)
$$

These minima apply to the specified family. Other required distinctions may raise them.

## 232.9. Failure of every bounded area

Let $D_t$ be the number of distinct rows required at a specified common value of the remaining readings at cut $t$. Let $K_t$ be the available number of spatial reports and $n_t$ the actual number of positions. The same area unit is used throughout.

**Theorem 232.5 (Unbounded spatial requirement).** Suppose every comparison succeeds. Suppose also that for each finite $N$ there is a finite $L_N$ such that

$$
n_t\leq N\quad\Longrightarrow\quad K_t\leq L_N
\qquad\text{at every cut }t.
\qquad (232.10)
$$

If $D_t\to\infty$, then $n_t\to\infty$ and $\mathcal A_t\to\infty$.

**Proof.** Fix $N$. Eventually $D_t>L_N$. By Theorem 232.4, $K_t\geq D_t$. Equation (232.10) therefore excludes $n_t\leq N$ at every sufficiently late cut. Since $N$ was arbitrary and $\sigma$ is fixed and positive, both conclusions follow. $\square$

The theorem permits a decrease at individual steps. Finiteness at each cut alone does not give the uniform bound (232.10). Nor does an increase of $b_t$ imply an increase of $D_t$. In Theorem 232.1 all the cases sharing a triple at one cut have the same row for the specified future tests.

## 232.10. The cosmological comparison

[Part I, Postulate 6](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/canon/part-i.md#L5156-L5196) distinguishes the current end of the open terminal path from its beginning. [Addendum 54, §§30–31](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-054-cosmological-state-classification-occurs-before-gravitational-projection.md#L701-L726) assigns the cosmological distinction to the compatible organizations of the peers. For area to be a well-defined reading of a cosmological macrostate, [Addendum 56, §§11–13](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-056-cosmological-boundary-area-occurs-before-the-scale-factor.md#L351-L388) requires

$$
\pi_\zeta(\mu)=\pi_\zeta(\mu')
\quad\Longrightarrow\quad
\mathcal A(\mu)=\mathcal A(\mu').
\qquad (232.11)
$$

The converse would require unequal areas for every two different macrostates. Equation (232.11) allows different organizations to have equal area. Even if area alone were required to distinguish the present end from the beginning, either a decrease or an increase could supply the distinction.

The four renewed labels of §232.3 give a direct comparison with [Addendum 226, §226.1](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md#L30-L61). Each label has count $b_t$. Writing $k=b_{t+1}-b_t$, the change of the four entries has report

$$
(k,k,k,k)\longmapsto(T,X,Y,Z)=(4k,0,0,0).
\qquad (232.12)
$$

The common count changes while the three contrasts remain fixed. An isotropic change of scale could also leave all three contrasts zero. A common ruler and a specified spatial comparison are required to decide between these possibilities.

For the same comoving shell under the isotropic projection of [Addendum 56, §§24–27](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-056-cosmological-boundary-area-occurs-before-the-scale-factor.md#L510-L558),

$$
\frac{a_{m+1}}{a_m}
=\sqrt{\frac{\mathcal A_{m+1}}{\mathcal A_m}}.
\qquad (232.13)
$$

If the same shell at successive cuts realizes the respective minima of (232.9), the same doubling of $b$ gives $\sqrt2$ in the first case and $\sqrt{(m+1)/m}$ in the second. The index $m$ specifies the length of the opening. No duration has been assigned to an increment of $m$.

A uniform bound on the cases realizing one pair of labels would supply a different sufficient condition. Suppose the $b_t$ cases of one renewed label are distributed over $n_t$ marks with at most $c$ cases at each mark. Counting the cases at the individual marks gives

$$
b_t=\sum_{x=1}^{n_t} M_t(x)\leq c n_t.
\qquad (232.14)
$$

At a fixed triple in Theorem 232.1, $2^t$ cases have the same label and mark. No fixed $c$ applies. The number of cases sharing a mark and the number of different answers required there are separate counts.

The area of a comoving shell, the native count of a gravitational horizon and the enclosing background enter distinct comparisons. Their identification would require further conditions, as in [Part IV, §§10.7–8](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/canon/part-iv.md#L8491-L8515), [Part IV, §10.33](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/canon/part-iv.md#L8779-L8793) and [Addendum 63, §§22–24](https://github.com/r2dscience/r2d-canon-publication/blob/e88a338499536b9cb008394d25b9618e835b66ce/addenda/addendum-063-fixed-reference-area-occurs-before-dark-energy-attribution.md#L527-L549).

## 232.11. Conclusion

The beginning $A$ and the beginning $B$ of §232.1 must remain distinguishable because the same further passage completes one and leaves the other incomplete. The identity of the individual switches can disappear from this comparison. In (232.6) the same requirement of completion distinguishes every opening, although the final answer has only two values.

The enclosing One determines which correspondences must remain distinguishable and which readings can supply the distinction. A fixed area becomes insufficient when the correspondences still required after the other readings are fixed exceed those the area can distinguish. If this occurs eventually for every bounded area under one calibration, Theorem 232.5 requires increasing spatial extent in the sense established there.

The restricted renewal of Addendum 231 requires an increase of the background while admitting the fixed set of marks of Theorem 232.1. An application to cosmological expansion therefore requires an independent identification of the complementary relationships that must remain spatially distinguishable and of the complete configurations admitted at a given area. Continued distinguishable replacement alone leaves the cosmological area undetermined.

## Formal verification

The five Lean 4.19.0 modules contain 68 named theorems. The formalization includes the inverse renewal, equality of every finite future report, the distinct openings at a common cut, the digitwise completion test and the exact finite capacities for the two spatial readings.

| Result | Lean modules |
|:---|:---|
| Recovery, the five-return test and the bound on distinct rows | Profiles |
| Group sizes, inverse maps, future reports and common endpoints | Renewals |
| Enumeration of binary assignments in both directions | Catalogue |
| Complementary endings, the common history and the two minimum counts | Pairings |
| Failure at bounded capacity, area factorization and the four contrasts | Area |

The logarithmic and square-root expressions in (232.9) and (232.13) are evaluated in the text. Physical identification of the receiving background, the spatial comparison and the area calibration remains separate.
