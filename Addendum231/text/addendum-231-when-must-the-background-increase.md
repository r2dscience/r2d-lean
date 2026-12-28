---
r2d_id: "addendum-231"
title: "R²D Addendum 231 — When Must the Background Increase?"
subtitle: "Required distinctions, permitted renewals and the necessity of nonreciprocity"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 231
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

The R²D Second Law identifies realized nonreciprocity with a positive increment of the enclosing background. Whether continued replacement requires that increment depends on the other realizations admitted by the same enclosing One. For a fixed uniform first reading and a nonempty family of successful uniform second readings, we prove that growth is necessary precisely when every successful second reading has fewer labels. We determine the least possible increment, give a necessary and sufficient incidence test for a proposed comparison and construct two families of permitted readings on the same eight cases. Both admit the observed doubling. Only one requires it. We give an explicit renewal using a fresh binary reference and a second renewal on the original domain. For a finite family of composable nondecreasing comparisons, repeated increase is unavoidable precisely when no reachable cycle consists entirely of reciprocal steps.

## 231.1. Realized and required nonreciprocity

For an oriented representative closure, [Part I, Postulate 5](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5101-L5144) and [Corollary 5](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5338-L5370) give

$$
\delta_{\mathcal C}\Phi_{n+1}
=\ln\frac{b^+}{b^-}
=\ln\frac{\nu_{n,a,H}}{\nu_{n,a,L}}\geq0.
\qquad (231.1)
$$

The increment is positive precisely when the realized complete-leg occurrence counts differ. This statement concerns the closure realized. A claim that the increase was required for continued replacement concerns every successful realization available at that cut.

**Definition 231.1 (Required distinction).** The enclosing comparison assigns to each first label an answer specifying the distinction on which further compatibility depends. For example, two labels may require different answers because a specified continuation is permitted from one and excluded from the other. A second reading succeeds if it supplies the required answer on every realized case and meets all the stated conditions of continuation.

The answer may be a complete classification of permitted continuations or the outcome of one designated test. A separate record that the next comparison can read belongs to the second reading. The demand and the permitted alternatives must be specified independently of which alternative is observed. This is the order of specification in [Addendum 186, §2](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L77-L101).

## 231.2. Eight cases and one distinction

Let one enclosing comparison realize the eight triples $(s,i,j)\in\{0,1\}^3$ once each. The first reading gives $(s,i)$. Suppose the next closure must distinguish agreement of $s$ and $i$ from disagreement. Put

$$
d=s\mathbin{\oplus}i=\begin{cases}
0,&s=i,\\
1,&s\ne i.
\end{cases}
\qquad (231.2)
$$

Consider three possible second readings of the same cases.

| Reading | Labels | Cases per label | Supplies $d$ |
|:---|---:|---:|:---|
| Initial $(s,i)$ | 4 | 2 | Yes |
| $A=(i,j)$ | 4 | 2 | No |
| $B=d$ | 2 | 4 | Yes |
| $C=(d,j)$ | 4 | 2 | Yes |

At fixed $(i,j)$ the two values of $s$ give opposite answers, so $A$ fails. Reading $B$ supplies $d$ directly. The first coordinate of $C$ supplies it as well. For each fixed $(d,j)$ both values of $i$ are available, and each determines one $s$.

**Proposition 231.1 (Dependence on permitted alternatives).** If the permitted family is $\{A,B\}$, every successful reading doubles the number of cases per label. For the family $\{A,B,C\}$, the increase is optional.

**Proof.** Only $B$ succeeds in the first family. In the second, $C$ also succeeds and retains the original group size. $\square$

The observation of $B$ is identical in the two comparisons. A further control holds the family $\{A,B\}$ fixed and replaces $d$ by a constant answer. Now $A$ succeeds. The necessity of doubling depends jointly on the answer required and the permitted ways of supplying it.

## 231.3. The least compatible change of the background

Fix one first reading of $M>0$ realized cases into $H$ labels of size $u$. Allow a family of uniform second readings. A candidate with $L$ labels of size $v$ satisfies

$$
M=Hu=Lv,\qquad \frac vu=\frac HL.
\qquad (231.3)
$$

Write $\mathcal S$ for the successful members of the permitted family. If the demand includes further renewals, success includes the ability to sustain them. Assume $\mathcal S$ is nonempty.

**Theorem 231.1 (Necessary increase).** Let $L_{\max}$ be the largest number of labels among the successful readings. Then

$$
\min_{\sigma\in\mathcal S}\ln\frac{v_\sigma}{u}
=\ln\frac{H}{L_{\max}}.
\qquad (231.4)
$$

Every successful reading requires an increase precisely when $L_{\max}<H$.

**Proof.** The possible label totals form a nonempty subset of $\{1,\ldots,M\}$. Its largest member is attained even if the family of descriptions is infinite. Equation (231.3) makes $v_\sigma/u$ a strictly decreasing function of $L_\sigma$. The logarithm is strictly increasing, giving (231.4) and the stated equivalence. $\square$

If $L_{\max}=H$, a successful reading of unchanged size exists and the minimum increment is zero. If $L_{\max}>H$, some successful reading decreases the group size. The latter case is excluded when every candidate must itself realize (231.1) at that receiver. If $\mathcal S$ is empty, the requirement fails and there is no realized minimum.

The number of labels, the number of possible continuations and the number of cases giving one label are different counts. To read (231.4) as a physical background increment, one must identify the two group sizes with the background counts and the label totals with the respective complete-leg counts, as in [Addendum 228, §228.1](../../Addendum228/text/addendum-228-what-must-a-return-renew.md). Equation (231.3) alone establishes the grouping relation.

## 231.4. The simultaneous upper and lower bounds

Let the required answer have $D$ values and let $h_a$ first labels give value $a$. Put $g=\gcd_a h_a$. By [Theorem 230.2](../../Addendum230/text/addendum-230-what-survives-the-same-background-increase.md), every successful uniform second reading satisfies

$$
\frac{H}{L_{\max}}\leq\frac vu\leq g\leq\frac HD.
\qquad (231.5)
$$

The left bound is set by the finest successful permitted reading. The right bounds are imposed by what must survive. In particular, if $g=1$, no successful uniform reading can increase the group size.

In §231.2 the required answers divide the four first labels into two pairs, giving $g=2$. The restricted family has $L_{\max}=2$. Both bounds on $v/u$ equal two. Adding $C$ leaves the upper bound unchanged and reduces the lower bound to one. Thus specifying the required answer alone cannot determine necessity.

## 231.5. Permitted pairs and realized cases

A proposed table of incidences may be specified only by which pairs are allowed. Let $I,J$ be finite first and second label sets of sizes $H,L$. Where a second label is assigned an answer, delete all pairs that disagree with the first answer. If the assignment is free, apply the following test to each permitted assignment. Write $\Gamma(S)$ for the set of remaining neighbors of a set $S\subseteq I$.

**Theorem 231.2 (Uniform realization).** Suppose every nonnegative whole entry is admissible on the remaining pairs and all other entries must vanish. A table of row sums $u$ and column sums $v$ exists if and only if

$$
Hu=Lv,\qquad u|S|\leq v|\Gamma(S)|
\quad\text{for every }S\subseteq I.
\qquad (231.6)
$$

**Proof.** Both totals count the same cases. The $u|S|$ cases on rows in $S$ must occur in their neighboring columns, which contain $v|\Gamma(S)|$ cases in all.

For sufficiency give each row $u$ distinct copies and each column $v$ distinct copies. On each permitted pair join every copy of the row to every copy of the column. A set of row copies using rows $S$ has at most $u|S|$ members and exactly $v|\Gamma(S)|$ neighboring column copies. It therefore has at least as many neighbors as members.

Take a matching of largest size. From any unmatched row copy follow unused edges to columns and matched edges back to rows. A reached unmatched column would give an alternating path. Exchanging the used and unused edges along that path enlarges the matching. Otherwise every reached column is matched to a reached row. The initial row is extra, and every neighbor of a reached row has been reached. This contradicts the preceding inequality. Thus all row copies are matched. Equal totals exhaust both sides. Counting matched copies on each original pair supplies the table. $\square$

This is Hall’s matching criterion applied to repeated labels. Four rows of weight one and two columns of weight two balance in total. If three rows can use only the first column, their required weight three exceeds its weight two. Raising both column weights to three violates the total equality. Unused capacity cannot be included in the realized count.

The theorem concerns the existence of a table under the stated permissions. When the cases and their actual correspondence have already been specified, [Theorem 230.1](../../Addendum230/text/addendum-230-what-survives-the-same-background-increase.md) tests that particular table.

## 231.6. Renewal of the comparison itself

The doubling in §231.2 accounts for one change in eight cases. Repeating the comparison requires a specification of the next first reading. Let the current cases be $(s,i,j,w)$, where $w$ ranges over a set $W$ of size $t>0$. There are $8t$ cases. The first label $(s,i)$ has $2t$ cases and the successful restricted reading $B=d$ has $4t$.

**Proposition 231.2 (Two renewals).** If the enclosing reference supplies both values of a fresh binary mark $a$ for each case, the correspondence

$$
((s,i,j,w),a)\longmapsto(d,a,j,(w,i))
\qquad (231.7)
$$

renews the four-label comparison with $4t$ cases per label. When $C$ is admitted, the correspondence

$$
(s,i,j,w)\longmapsto(d,j,i,w)
\qquad (231.8)
$$

renews it on the original domain with $2t$ cases per label.

**Proof.** In (231.7) the new index ranges over $W\times\{0,1\}$. The old $i$ and $d$ recover $s=d\oplus i$. Every other coordinate is present, so the correspondence is a bijection from the extended domain onto the new one. Its $16t$ cases give $4t$ for each $(d,a)$. The same inverse for $s$ and an exchange of positions invert (231.8). Its $8t$ cases give $2t$ for each $(d,j)$. $\square$

The first construction keeps the previous $i$ in the joint index. A reader of $d$ alone cannot recover it. Preservation of the cases in the enclosing correspondence and readability of their distinctions at a particular boundary are separate requirements.

**Corollary 231.1 (Finite total).** At fixed finite $M$ with $D\geq1$ required answers, $v\leq M/D$. Indefinitely many strict increases of a nondecreasing whole count require an unbounded family of realized totals or departure from the fixed counting assumptions.

**Proof.** Each required answer occupies at least one label. Thus $Dv\leq Lv=M$. After $n$ strict increases in a fixed whole unit the count has increased by at least $n$. $\square$

The reference in (231.7) supplies the enlargement on every repetition. Counting the eight original cases again would leave their total unchanged.

## 231.7. Necessity over a sequence of closures

Let finitely many comparison types and allowed steps specify all the context needed for further replacement. Each step preserves the required distinctions and has a fixed factor $r\geq1$. Require that every indicated path be realizable, including repeated traversal of its cycles. Assume an initial type with at least one indefinite continuation. A unit step has $r=1$.

**Theorem 231.3 (Sustained necessity).** Every infinite continuation has infinitely many strict increases if and only if no reachable directed cycle consists entirely of unit steps. If there are $k$ reachable types and no such cycle, each $k$ successive steps contain a strict increase.

**Proof.** A reachable unit cycle can be repeated after any path reaching it. This gives a continuation whose increases are confined to the initial finite path. Conversely, $k$ successive unit steps visit $k+1$ types counted with repetition. Two visits must have the same type. The intervening steps form a reachable closed walk of unit steps and contain a unit cycle. Thus every block of $k$ steps includes an increase, proving both assertions. $\square$

With finitely many allowed steps let $\epsilon$ be the least positive value of $\ln r$ in the reachable comparison when there is no unit cycle. Summing over disjoint blocks gives

$$
\ln\frac{b_n}{b_0}\geq
\left\lfloor\frac nk\right\rfloor\epsilon.
\qquad (231.9)
$$

A successful unit step can therefore coexist with sustained necessity. Conversely, a single observed strict step cannot exclude a reachable unit cycle. [Theorem 228.3](../../Addendum228/text/addendum-228-what-must-a-return-renew.md) tests the further whole-count condition required before all the proposed paths may be declared realizable. Repeating the four-switch factor $9/4$ alone $m$ times would require $4^m\mid b_0$.

## 231.8. A discriminating comparison in muscle

[Addendum 164, §9.1](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/addenda/addendum-164-where-is-entropy-produced.md#L354-L384) distinguishes recovery of an elastic displacement from renewal of the force reference before the opposed step. Take as the required distinction the ability to complete a specified further shortening passage at a prescribed load. Preparations with equal initial occupancy can then require different answers if they admit different completions.

First classify the preparations by the further passage each can sustain. Specify which changes of the chemical and mechanical references are permitted while preserving that classification. Then establish the opposed complete-leg counts and the receiving background for each proposed renewal. Recoverable work, stored elastic energy and changes of the apparatus enter the comparison wherever they alter the available continuations.

A successful zero-increment renewal excludes necessity at the specified cut. A repeatable cycle of such renewals excludes sustained necessity. An observed positive increment establishes realized nonreciprocity under (231.1). The further conclusion of necessity requires independent grounds for excluding all successful reciprocal alternatives. ATP turnover alone supplies neither the classification nor that exclusion.

This distinction is consistent with [Part III, §§6.23–6.25](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-iii.md#L3034-L3072). A readable record can occur in a reciprocal comparison, and a nonreciprocal closure need not retain the record required for the next passage.

## 231.9. Conclusion

The enclosing One determines which differences must remain distinguishable for another replacement to be possible. Its permitted correspondences determine whether those differences can be sustained at unchanged background. Growth is necessary at a cut when every successful permitted comparison requires it. Growth is necessary repeatedly when the required distinctions cannot be sustained along any reachable cycle of reciprocal comparisons under the conditions of Theorem 231.3.

The first conclusion is a test of alternatives at one boundary. The second concerns their composition. Neither identifies the physical origin of the fresh reference in (231.7) or determines the terminal orientation postulated in [Part I, Postulate 6](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-i.md#L5156-L5196). A change of the cosmological scale relation would require its own calibrated identification, as specified in [Part IV, §§10.7–10.8](https://github.com/r2dscience/r2d-canon-publication/blob/dfef32f5a0e8778f0b5b8cd9172479c09a8da19d/canon/part-iv.md#L8491-L8515).

## References

1. P. Hall. On Representatives of Subsets. *Journal of the London Mathematical Society* **s1-10** (1935), 26–30. [doi.org/10.1112/jlms/s1-10.37.26](https://doi.org/10.1112/jlms/s1-10.37.26).

## Formal verification

The four Lean 4.19.0 modules contain 60 named theorems. They include the finite maximum over a nonempty family, both directions of the matching criterion for integer tables and the construction of a continuation repeating a reachable unit cycle.

| Result | Lean modules |
|:---|:---|
| Existence of an optimum, strictness, equality and the finite capacity bound | Necessity |
| Eight-case comparison, change of alternatives and inverse maps for both renewals | Renewal |
| Matching, repeated labels, prescribed margins and the four-row obstruction | Hall |
| Repetition of a unit cycle, the finite window and sustained necessity | Continuation |

The formalization uses a strict or unit mark for each step of the last theorem. The logarithmic bound follows in the text. The identification of the admissible comparison in muscle and the physical conditions that sustain it require independent evidence.
