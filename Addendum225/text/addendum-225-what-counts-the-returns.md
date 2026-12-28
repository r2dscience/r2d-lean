---
r2d_id: "addendum-225"
title: "R²D Addendum 225 — What Counts the Returns?"
subtitle: "Closure, finite resolution and the retention of a recurrence count"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 225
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

The closure that defines one return can recur while the enclosing comparison distinguishes successive realizations of that return. An exact tally survives replacement precisely when all admitted histories with the same retained answer contain the same number of returns. For one indefinitely repeatable unit, a stable record is either exact or eventually periodic. A record that identifies any two distinct counts precludes a nonzero additive reading of their duration, although a relative calibration can survive.

A reporting requirement at the boundary of each group and one return into the next group imposes a lower bound of $2^k+1$ distinguishable answers after $k$ levels of grouping. A sharp bound is obtained for a record required to retain the first completion thereafter. If the same stable classification of counts applies to both returns and groups at the two permitted positions, it is either constant or exact. These results give sufficient conditions for the finite exchange of [Addendum 224](../../Addendum224/text/addendum-224-what-makes-a-return-a-clock.md) and specify how an unfinished enclosing relationship can retain a subordinate tally before completing a return of its own.

## 225.1. Closure and the domain of the count

The boundary that determines which subordinate realizations count as one specifies an equivalence among them. A further comparison can distinguish several occurrences of that One. In [Part I, §3.7](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-i.md#L1651-L1708) the expression $N_{\mathcal D_R}(\chi)$ identifies both the transition class $\chi$ and the recurrence-comparison domain $\mathcal D_R$ within which its completed realizations are counted. The multiplicity $W$ of the class gives the number of possibilities classified together. The same class can be realized repeatedly without a change in $W$.

Consider the two molecular switches of [Addendum 214, §§2–3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-214-what-must-occur-together.md#L42-L76). A return $Q$ consists of eight changes beginning and ending at $00$. Four places are available for such returns. The enclosing requirement pairs each return with a complement, with the assignment of partners left open. Let the first $i$ places contain copies of $Q$.

| Copies already assigned | Local reading | Places required for complements | Further consecutive copies permitted |
|---:|:---:|---:|:---|
| $0$ | $00$ | $0$ | $0,1,2$ |
| $1$ | $00$ | $1$ | $0,1$ |
| $2$ | $00$ | $2$ | $0$ |

The maximum further number is $2-i$. Its value determines $i$ on these three initial assignments. All three have the same local reading. The enclosing distinction consists in which completions remain compatible with the assigned places.

Four local closures occur in both $(Q,Q,\bar Q,\bar Q)$ and $(Q,Q,Q,\bar Q)$. Only the first arrangement fulfills the pairing requirement. Thus the local count alone cannot decide completion of the enclosing One. The example specifies a finite comparison. Its application to muscle requires the separate test described in [Addendum 214, §15](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-214-what-must-occur-together.md#L268-L285).

## 225.2. Exact retention of the count

**Definition 225.1 (Retained tally).** Fix an origin and a family $\mathcal H$ of histories admitted by the enclosing comparison. Let $N(h)$ count the completed returns of a specified unit in $h$, and let $R(h)$ be the entire answer available to the proposed reader. The answer retains the tally if there is a function $f$ on its attained values such that $f(R(h))=N(h)$ for every admitted $h$.

**Proposition 225.1 (Recovery).** The retained tally exists if and only if

$$
R(h)=R(g)\quad\Longrightarrow\quad N(h)=N(g).
\qquad (225.1)
$$

**Proof.** Application of $f$ proves necessity. Under (225.1) each attained answer can be assigned the common count of all histories giving that answer. This assignment proves sufficiency. $\square$

This is the criterion of [Addendum 157](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-157-what-closure-carries-across-a-boundary.md#L30-L36) applied to a recurrence count. If an admitted extension of a history adds a positive count while restoring the entire answer, (225.1) fails. Every function of that answer still identifies the two histories. An intervening trace capable of distinguishing them would be an additional retained record.

**Proposition 225.2 (Counts along admitted paths).** Let histories be all finite paths from an origin $o$ in a directed graph. A vertex $s$ gives a readable answer $V(s)$. An edge from $s$ to $s'$ contributes $a\ge 0$ whole returns. A function $f$ gives the exact count on every path if and only if

$$
f(V(o))=0,\qquad f(V(s'))=f(V(s))+a
\qquad (225.2)
$$

on every edge reachable from $o$.

**Proof.** Compare the count on each path to $s$ with the count on its extension by the edge. The empty path and these comparisons give (225.2). Conversely induction on path length gives the count of every path. $\square$

A reachable closed path carrying a positive count contradicts (225.2). The absence of a closed path is insufficient for recovery. Consider two paths from $o$ to a common finish, with distinct intermediate vertices. Let the first path have increments $(0,1)$ and the second $(1,1)$. Every edge advances one stage. The final vertex admits two different totals even if every vertex is individually readable.

## 225.3. Stability and periodicity

**Definition 225.2 (Stable reading).** Suppose one unit can be repeated from a common origin and the retained answer is a function $R(n)$ of the number $n$ of completed returns. The reading is stable when

$$
R(i)=R(j)\quad\Longrightarrow\quad R(i+t)=R(j+t)
\qquad (225.3)
$$

for all nonnegative integers $i,j,t$. It suffices to impose (225.3) for $t=1$ and iterate.

The assumption of unrestricted continuation in this definition permits a classification of the possible readings. A finite comparison may admit only some continuations. In §225.1, even the admissibility of another copy depends on a distinction that the local reading omits.

**Theorem 225.1 (Classification of stable readings).** A stable reading is either injective or there are unique integers $\mu\ge 0$ and $p>0$ such that for $i<j$,

$$
R(i)=R(j)\quad\Longleftrightarrow\quad
\mu\le i\ \text{and}\ p\mid(j-i).
\qquad (225.4)
$$

**Proof.** In the noninjective case choose the least $\mu$ whose answer occurs again. Let $p$ be the least positive distance to the next such occurrence. Stability gives $R(n)=R(n+p)$ for every $n\ge\mu$. Suppose $\mu\le i<j<\mu+p$ and $R(i)=R(j)$. Advance both positions by $\mu+p-i$. Periodicity gives $R(\mu)=R(\mu+j-i)$, contradicting the minimality of $p$. The $p$ positions in the first period are therefore distinct. Reduction by periods gives (225.4) for all later positions. No earlier position repeats by the choice of $\mu$. The first repeated position and its least return distance are uniquely determined. $\square$

If $R(1)=R(2)$, stability identifies all positive counts. The origin may remain distinct. An identification of one and three can retain parity. Conversely the reading $\min(n,2)$ distinguishes one from every larger number while identifying two with three.

**Corollary 225.1.1 (Initial range).** If a stable record attains at least $K$ distinct values, its first $K$ values, at positions $0,\ldots,K-1$, are distinct.

**Proof.** A repetition at $i<j$ gives period $j-i$ from $i$ onward. Every answer then has a representative strictly before $j$. If $j<K$ the total number of answers is less than $K$. $\square$

## 225.4. Retention of a ratio and loss of accumulated duration

**Proposition 225.3 (Additive reading).** Let $D(n)$ be an additive real reading of successive repetitions of one unit. Suppose $D(n)$ is recoverable from $R(n)$. If $R(i)=R(j)$ for any $i<j$, then $D(n)=0$ for every $n$.

**Proof.** Additivity gives $D(0)=0$ and $D(n)=nD(1)$. Recovery implies $iD(1)=jD(1)$, so $D(1)=0$. $\square$

This obstruction concerns the duration readable from the specified answer. A further comparison may retain a count that has ceased to be available at that boundary.

**Proposition 225.4 (Relative reading).** Let $x_h,y_h$ be two positive whole-recurrence counts on a matched passage $h$. The ratio $y_h/x_h$ is recoverable from $R(h)$ if and only if

$$
R(h)=R(g)\quad\Longrightarrow\quad y_hx_g=y_gx_h.
\qquad (225.5)
$$

**Proof.** Apply the recovery argument of Proposition 225.1 to the ratio and clear the positive denominators. $\square$

A record retaining the reduced pair $(2,3)$ gives the same correct conversion for $(2,3)$ and $(4,6)$. It leaves open whether the reduced group occurred once or twice. Theorem 224.1 requires proportionality over all passages for one common calibration. Equation (225.5) requires proportionality within each class of histories that the record identifies. The conversion can remain readable after the number of applications of that conversion has been lost.

## 225.5. Continuations and the resolution of a return count

For $i<j\le B$ append $B-j$ returns to each position. Only the second reaches $B$. If the comparison admits these continuations and must report a first completion at $B$, a stable record must distinguish all $B+1$ positions from the origin through completion. This is the counting argument of [Addendum 185, §§1–2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L33-L47).

**Definition 225.3 (Admitted completion tests).** Let $E$ consist of the pairs $(B,t)$ of positive integer thresholds and nonnegative integer continuations available in a comparison. At count $n$ the test returns the truth value of $n+t\ge B$. Each test in $E$ is defined at every count under comparison.

**Theorem 225.2 (Separation of counts).** The family of test answers determines every nonnegative integer $n$ exactly if and only if

$$
\text{for each }k\ge 0\text{ there exists }(B,t)\in E
\text{ with }B=k+1+t.
\qquad (225.6)
$$

**Proof.** An answer differs at $k$ and $k+1$ precisely when $k+t<B\le k+1+t$. This gives the asserted equality. The same test distinguishes $k$ from every larger count. $\square$

If every common continuation is available, a largest threshold $B$ gives precisely the distinctions of $\min(n,B)$. Every adjacent pair below $B$ can be separated, and no test distinguishes counts at or above $B$. Unbounded thresholds with all continuations suffice for exact counting. With thresholds restricted to powers of two and $t$ to zero or one, the values $5$ and $6$ are both absent from the possible differences $B-t$.

A comparison of one completed group with two can impose the same initial resolution even if zero and one group have the same report. For $i<j\le B$ take $t=2B-j$. Then

$$
\left\lfloor\frac{i+t}{B}\right\rfloor=1,\qquad
\left\lfloor\frac{j+t}{B}\right\rfloor=2.
\qquad (225.7)
$$

If both continuations are admissible, a record capable of giving these reports must distinguish the initial positions. The test identifies what must already have survived in a sufficient record.

## 225.6. Two reporting positions at each replacement

**Definition 225.4 (Comparison at two cuts).** Fix an integer $b\ge 2$. Let $b$ successive returns count as one complete group. At level $j$ let $R_j$ be a stable reading. At completion of $n$ groups and again one return into the next group, require a single function $D_j$ of the lower reading to satisfy

$$
D_j(R_j(bn))=D_j(R_j(bn+1))=R_{j+1}(n)
\qquad(n\ge 0).
\qquad (225.8)
$$

The cut is a position at which a report is required. The function receives no separate indication of the cut used. The lower records at $bn$ and $bn+1$ may differ. The rules and the sets of answers at successive levels may also differ.

For groups of three, the parity of $3n$ determines the parity of $n$. The additional cut in (225.8) rules out the use of parity at both levels. One return and three returns are both odd, but the required reports concern zero and one complete group respectively.

**Theorem 225.3 (Resolution under repeated grouping).** Suppose (225.8) holds at $k$ successive levels and $R_k(0)\ne R_k(1)$. Then $R_0$ has at least $2^k+1$ distinct answers. In particular its values through count $2^k$, including the origin, are all distinct.

**Proof.** Set $S_0=\{0\}$ and define

$$
S_{r+1}=\{bx+e:x\in S_r,\ e\in\{0,1\}\}.
\qquad (225.9)
$$

The $2^r$ positions of $S_r$ are less than $b^r$. At level $k-r$ they all give $R_k(0)$ after the $r$ remaining comparisons. The position $b^r$ gives $R_k(1)$ after the same comparisons. Its answer at level $k-r$ therefore differs from every answer on $S_r$.

The positions of $S_0$ are trivially distinguished. Suppose the answers on $S_r$ are distinct at level $k-r$. For different $x,y\in S_r$, equality of any lower answers at $bx+e$ and $by+f$ would identify the answers at $x$ and $y$ by (225.8). For a common $x$, equality at $bx$ and $bx+1$ would by stability identify every position thereafter, including $b^{r+1}$, with $bx$. This contradicts the distinction just proved. Thus all positions of $S_{r+1}$ are distinguished. Induction gives $2^k$ distinct answers on $S_k$ and one further answer at $b^k$. Corollary 225.1.1 gives the initial range. $\square$

For $b=3$ and $k=2$ the five positions used in the proof are $0,1,3,4,9$. The conclusion also distinguishes $0,1,2,3,4$. The intermediate position two must remain distinguishable even though no final report is required there.

## 225.7. Persistent recognition of the first completion

The distinction between zero groups and one group can disappear at the second completion. A persistent report must distinguish zero from every positive number of completed groups.

**Theorem 225.4 (Sharp bound at selected cuts).** Let $B\ge 1$ and let $S$ be a nonempty subset of $\{0,\ldots,B-1\}$ with largest member $M$. At every position $nB+s$ with $n\ge 0$ and $s\in S$, require a function of a stable record to report whether $n>0$. The smallest possible number of distinct record values is

$$
\boxed{M+2.}
\qquad (225.10)
$$

**Proof.** Suppose $R(i)=R(i+d)$ for $i\le M$ and $d>0$. Stability gives equality at $M$ and $M+d$, and iteration of the same equality gives $R(M)=R(M+Bd)$. Both positions are required at the same offset $M$. The first has no completed group and the second has $d$. Hence each position through $M$ must differ from every later position. This requires $M+2$ values including a further value after $M$.

Conversely the stable record

$$
R(n)=\min(n,M+1)
\qquad (225.11)
$$

suffices. At all required cuts before completion its value is at most $M$. At all required cuts thereafter its value is $M+1$, since $B>M$. $\square$

For (225.8) repeated $k$ times the offsets in each group of size $b^k$ are precisely $S_k$ in (225.9). Their largest member satisfies

$$
M_0=0,\qquad M_{k+1}=bM_k+1,\qquad M_k=\frac{b^k-1}{b-1}.
\qquad (225.12)
$$

The minimum in (225.10) can be attained at successive levels. For an upper record limited to $M_k+1$, let the lower record stop at $bM_k+2$. Divide each lower value below this limit by $b$ and take its integer part. Assign the limiting value to $M_k+1$. For $n\le M_k$ both positions $bn,bn+1$ are below the lower limit and give $n$. For $n\ge M_k+1$ both reach the limit. Starting with the two possible reports at the highest level gives the required construction by induction.

For a first completion at nine returns the comparison gives the following exact minima.

| Required offsets in each group | $M$ | Last value in (225.11) | Distinct values |
|:---|---:|---:|---:|
| $0$ | $0$ | $1$ | $2$ |
| $0,1,3,4$ | $4$ | $5$ | $6$ |
| $0,1,\ldots,8$ | $8$ | $9$ | $10$ |

The middle record reaches five after the last required negative answer. The next report is due at nine. No conclusion of completion at five is warranted. The bound counts the values of the record under the specified schedule. A mechanism responsible for identifying those cuts would require its own accounting. The necessity proof uses repeated groups with no prescribed final group.

## 225.8. The same classification under regrouping

**Corollary 225.3.1 (Constant or exact reading).** Suppose a stable record $R$ gives the same classification of counts in the return unit and in the group unit. If one function $D$ satisfies

$$
D(R(bn))=D(R(bn+1))=R(n)\qquad(n\ge 0),
\qquad (225.13)
$$

then $R$ is either constant or injective.

**Proof.** If $R(0)=R(1)$, stability gives constancy. Otherwise the same comparison can be iterated to every depth $k$. Theorem 225.3 distinguishes all counts through $2^k$. Every finite pair of counts lies in such a range. $\square$

A fixed finite boundary therefore cannot maintain a nonconstant classification satisfying (225.13) for arbitrarily many repetitions. A finite record with $K$ values can meet the hypothesis of Theorem 225.3 at depth $k$ only if $2^k+1\le K$. It can still count exactly on a prescribed finite domain. Changes of domain and resolving power are treated in [Addendum 185, §3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L78-L104).

## 225.9. Resolution sufficient for reciprocal calibration

Let $C(p,q)$ be the retained report of two directed counts in [Addendum 224, §6](../../Addendum224/text/addendum-224-what-makes-a-return-a-clock.md). Write $R(n)=C(n,n)$ for the balanced reading. Consider

$$
C(p,q)=\min(2,pq),\qquad R(n)=\min(2,n).
\qquad (225.14)
$$

This stable balanced reading separates one from every larger count. The symmetric report survives the change $(p,q)\mapsto(2p/3,q)$ on all positive integral instances. The original product is at least three and the new product at least two. The exchange gives

$$
(3,3)\longrightarrow(2,3)\longrightarrow(3,2)\longrightarrow(2,2).
\qquad (225.15)
$$

The product of the factors is $2/3$. Equation (225.14) identifies the two balanced counts actually compared.

**Corollary 225.3.2 (Finite reciprocal comparison).** Let the change with positive factors $a/b,c/d$ and the exchange of directions preserve $C$ at the three steps of (224.9). Suppose $R$ satisfies the hypotheses of Theorem 225.3 at $k$ levels with any common group size $g\ge 2$. If $\max(bd,ac)\le 2^k$, then $ac=bd$.

**Proof.** The exchange gives $R(bd)=R(ac)$. Theorem 225.3 distinguishes all counts through $2^k$, so $bd=ac$. $\square$

Under (225.13) a single nonconstant distinction suffices to ensure exactness on all balanced counts. Both results require the specified grouping and cuts. Recursive replacement allows a receiving boundary to retain a different classification.

## 225.10. Conclusion

A completed return can count as one on every occasion. The number of occasions is readable wherever the enclosing comparison retains distinctions sufficient for that tally. A clock can contain both the returning mark and a register that distinguishes the returns. If a positive number of returns restores the entire answer, including the register, the comparison has lost the means of numbering that return.

The four places in §225.1 distinguish successive copies of $Q$ before the enclosing arrangement has completed once. To count completed arrangements, each must in turn be available as one occurrence within a comparison that retains their tally. This supplies the count condition for the role assigned to the largest presently unclosed relationship in [Part IV, §§10.26–28](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-iv.md#L8707-L8735). A comparison can distinguish progress within it without first completing a recurrence of its own. Whether a more encompassing relationship distinguishes its recurrences is a separate question.

## Formal verification

The accompanying Lean 4.19.0 project contains 133 named theorems. Of these, 23 are the unchanged exchange results of the Mirror module of Addendum 224.

| Result | Lean modules |
|:---|:---|
| Recovery, counts along paths, complete return and the two-path obstruction | Passage |
| Classification of stable readings and consequences of a repeated answer | ReturnPeriod |
| Relative calibration and obstruction to a nonzero additive tally | Ratio |
| Thresholds, continuation tests and separation of adjacent counts | Enclosing |
| Resolution at two cuts and the initial range of distinct readings | TwoCuts, Compact |
| Persistent completion, minimum number of values and successive attainment | Finish |
| Exchange, restricted resolution, constant or exact reading and truncation | Mirror, Resolution |

The additive obstruction is verified for natural-valued readings. The real-valued version follows by repeated addition in Proposition 225.3. The formal lower bound for persistent recognition uses the last required offset, and the construction works at every offset through it. The geometric sum in (225.12) follows from the verified recurrence. The physical availability of a grouping, a schedule or a recurrence reference is specified by the enclosure.
