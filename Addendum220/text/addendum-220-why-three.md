---
r2d_id: "addendum-220"
title: "R²D Addendum 220 — Why Three?"
subtitle: "What survives a change of correspondence at fixed multiplicity"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 220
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

Addendum 219 determined the largest common angular separation of three nonnegative contribution profiles from the profile of their enclosing One. The present question concerns the number of contributions. Two classifications of a common multiplicity admit at most three kinds of change of a joint answer when changes are distinguished by which separate answers survive. The smallest change of partnership preserving the number of partners of every alternative acts on four alternatives. On these four, the three kinds of change occur equally often. Each preserves exactly one of three binary classifications.

When the receiving boundary retains both endpoints of a change without retaining their order, the three contributions attain the magic angle together. Conversely, under local equality of the two replacement counts, simultaneous attainment requires precisely the four joint answers of the complete binary comparison. Removing local equality admits one further case, a comparison with one answer missing. Erasing the partner while retaining the same four answers can reduce every angle to zero. These results identify the enclosing requirements that select three and the distinctions that an angular measurement alone leaves unresolved.

## 220.1. The alternatives counted by the enclosing One

In [Addendum 218, §9](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-218-when-the-moon-returns.md#L328-L370) the same three coefficient totals were obtained by combining $M_2$ with $Q_1$ and by combining $N_2$ with $O_1$. Both records contained one semidiurnal term, one diurnal term and one extra radial mark. The distinction lost in the totals was which term carried that mark.

**Definition 220.1 (Joint answer).** Let $P$ and $Q$ classify a common finite domain $\Omega$ of compatible realizations. Let the receiving boundary count each distinct admitted joint answer once. Its catalogue is

$$
X=\{(P(\omega),Q(\omega)):\omega\in\Omega\},\qquad N=|X|>1.
\qquad (220.1)
$$

Use $P,Q$ also for the two coordinate readings on $X$. The enclosing multiplicity specifies the admissible joint answers. Neither independence of the readings nor equality of the numbers of realizations of those answers is required.

Comparison of two entries of the catalogue admits four combinations of equality.

| First answer retained | Second answer retained | Readable result |
|:---:|:---:|:---|
| Yes | Yes | Same joint answer |
| Yes | No | Only the first answer survives |
| No | Yes | Only the second answer survives |
| No | No | Both answers change |

The first line permits a change of the subordinate realization within a single joint answer. At the receiving boundary that line counts as a return. Restricting the comparison to *different joint answers* leaves at most three contributions.

If the second answer is completely determined by the first, preserving the first while changing the second is impossible. The comparison here requires two readings of a common domain, as in [Addendum 217, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-217-what-must-different-intelligences-agree-upon.md#L45-L89). Their relationship determines which of the last three lines can occur.

## 220.2. Retention of the two endpoints

Admit all ordered comparisons $(x,y)$ with $x,y\in X$ and $x\ne y$. The admission of a comparison makes no assignment of a physical transition between its endpoints. Classify the comparisons by the three kinds of change in §220.1. Let $m_P,m_Q,m_0$ count those retaining only $P$, only $Q$, and neither. Then

$$
m_P+m_Q+m_0=N(N-1).
\qquad (220.2)
$$

For each comparison retain the unordered label $\{x,y\}$. This replacement preserves the partner of each answer and erases the order in which the partners were read.

**Lemma 220.1 (Agreement of changes).** For each nonempty type $i$, its squared projection on the enclosing profile is $m_i/[N(N-1)]$.

**Proof.** Every unordered label occurs twice, entirely within one type. The nonzero entries of the profile $v_i$ are $m_i/2$ copies of two. In the notation of [Addendum 219, §§2–3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-219-what-does-the-magic-angle-count.md#L47-L142), distinct profiles have zero cross-agreement. Thus

$$
\begin{aligned}
Q_i=B_i&=2m_i,\qquad T=2N(N-1),\\
\cos^2\theta_i&=\frac{B_i^2}{Q_iT}=\frac{m_i}{N(N-1)}.
\end{aligned}
\qquad (220.3)
$$

This gives the assertion. $\square$

For three active types, attainment of the common bound of Theorem 219.1 is equivalent to $m_P=m_Q=m_0$. Equality of the three totals suffices here because the retained label already determines the type.

## 220.3. The smallest change of partnership

Call two distinct alternatives partners under a classification when their answers agree. Its partnership relation is the set of unordered pairs of such alternatives. Compare two classifications on the same domain, requiring the number of partners of each alternative to remain fixed.

**Proposition 220.1 (Minimum exchange).** Among all changes of the partnership relation satisfying this requirement, the smallest nonempty change removes two pairs and introduces two pairs. Exactly four alternatives are affected. Restricted to those alternatives, the old and new classifications are different pairings.

**Proof.** At every alternative the numbers of lost and gained incidences agree. Hence the total numbers of lost and gained pairs agree. If only one pair were lost, its two endpoints would have to regain each other. If two lost pairs shared an endpoint, that endpoint would need two partners among the other two affected alternatives. Both lost pairs would have to be restored.

The two losses must therefore be disjoint. Write them $ab,cd$. Each of the four endpoints needs one new partner. The two possible gains are $ac,bd$ or $ad,bc$. Either is realized by changing one partition of four alternatives into two pairs to another such partition.

Take $ac,bd$ as the gains. An unchanged old pair $ad$ would, together with $ab$, make $bd$ an old pair by transitivity. The pair $bc$ would likewise make $ac$ an old pair. Neither is possible. Thus the indicated pairs exhaust the old and new partnerships among these four alternatives. $\square$

Name $a,b,c,d$ by the joint answers $00,01,10,11$. Each of the six unordered pairs of answers now belongs to exactly one of the following lines.

| Reading preserved | First pair | Second pair | Ordered changes |
|:---|:---:|:---:|---:|
| First answer | $ab$ | $cd$ | 4 |
| Second answer | $ac$ | $bd$ | 4 |
| Agreement of the answers | $ad$ | $bc$ | 4 |

In the last line both binary answers reverse. Whether they agree is preserved. Interchanging the names of the alternatives of either question interchanges agreement and disagreement but leaves the partition unchanged. The three lines are the complementary pairings of [Addendum 182, §1](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-182-counting-before-the-shared-index.md#L31-L61).

Ordered by the six pair labels in this table, the profiles are

$$
\begin{aligned}
v_P&=(2,2,0,0,0,0),\\
v_Q&=(0,0,2,2,0,0),\\
v_0&=(0,0,0,0,2,2).
\end{aligned}
\qquad (220.4)
$$

Each profile has $Q_i=B_i=8$. The enclosing profile has $T=24$. Thus

$$
\boxed{\displaystyle
\cos^2\theta_i=\frac{8^2}{8\cdot24}=\frac13,
\qquad \theta_i=\arccos\frac1{\sqrt3}\simeq54.7356^\circ.}
\qquad (220.5)
$$

Two distinct contribution profiles make a right angle. The magic angle compares each contribution with their enclosing One. These counts apply to the four affected alternatives. A larger catalogue containing unchanged alternatives requires its own comparison.

## 220.4. The converse under local balance

**Definition 220.2 (Local balance).** At each $x\in X$ require that the class containing $x$ have the same size under each classification. Write this size, including $x$, as $t_x$. Thus the two questions admit equally many replacements at each particular joint answer.

**Theorem 220.1 (Balanced equality).** Under local balance the three types attain the common bound of (220.5) together if and only if $N=4$ and $t_x=2$ at every answer. In that case the catalogue is a complete two-by-two table up to naming.

**Proof.** Fix $x$ and put $t=t_x$. The $t$ entries of its first class have distinct second answers because the joint answers are distinct. At each such entry local balance gives a second class of size $t$. These classes are disjoint, so $N\ge t^2$. Starting at $x$, the numbers of changes retaining only the first answer, only the second answer and neither answer are

$$
t-1,\qquad t-1,\qquad N+1-2t.
\qquad (220.6)
$$

The last exceeds either of the first two by

$$
N+2-3t=(N-t^2)+(t-1)(t-2)\ge0.
\qquad (220.7)
$$

Both summands are nonnegative at every positive integer $t$. Equality requires $N=t^2$ and $t\in\{1,2\}$. Since $N>1$, only $N=4,t=2$ remains. Summation over starting answers cannot cancel any positive excess. Lemma 220.1 therefore gives necessity. Conversely, at four answers with two per class, every starting answer admits exactly one change of each kind. Each classification has two classes, and all four intersections are occupied. $\square$

For comparison take six alternatives with the old pairs $12,34,56$ and new pairs $16,23,45$. Rotation through two places and reflection exchanging 1 and 2 act transitively while preserving both partitions. Every alternative loses one partner and gains one. There are now three choices retaining neither answer at each starting point.

| Count | First only | Second only | Neither |
|:---|---:|---:|---:|
| Choices per starting point | 1 | 1 | 3 |
| Ordered comparisons | 6 | 6 | 18 |
| Squared projection | $1/5$ | $1/5$ | $3/5$ |

Among the remaining pairs one can select either $14,25,36$ or $13,25,46$ as a complete pairing. The four-alternative comparison left only one such pairing.

## 220.5. Angular equality without local balance

**Theorem 220.2 (Unrestricted equality).** Retain the unit count of distinct joint answers and the endpoint comparison of §220.2. Equal positive counts of the three types occur precisely for the complete two-by-two table or for that table with one cell absent, up to naming.

**Proof.** Regard the occupied joint answers as a table of cells. Let $r,c$ be the largest row and column sizes. Exchange the two readings if needed so that $r\le c$. There are at least $c$ occupied rows, since a column of size $c$ meets that many rows. Write $b$ for the number of occupied rows and $a_j$ for their sizes. The ordered changes preserving only the row satisfy

$$
\begin{aligned}
m_P&=\sum_{j=1}^b a_j(a_j-1)\le r\sum_{j=1}^b(a_j-1)\\
&=r(N-b)\le r(N-r)\le N^2/4.
\end{aligned}
\qquad (220.8)
$$

Equality of the three counts requires $m_P=N(N-1)/3$. Thus $N\le4$. Since each of the three types must contain an unordered pair, $N\ge3$.

At $N=4$ each reading contributes four directed agreements. A class of three already contributes six. Two classes of size two are required in each reading. The four distinct cells fill the table. At $N=3$ each reading contributes two directed agreements, requiring one class of two and one singleton. Exactly one cell is missing. Both arrangements give equal counts by inspection. $\square$

For $00,01,10$ the pairs $00,01$ and $00,10$ preserve the row and the column respectively. The pair $01,10$ preserves neither. Each profile gives the magic angle. Yet $01$ has no partner in its column and $10$ has none in its row. Testing the availability of both replacements at every answer resolves the ambiguity.

The retained label can alter the angle even on the complete square. Keep the same twelve ordered changes as in §220.3 and retain only the starting answer. Each of the three profiles then equals $(1,1,1,1)$. Each is proportional to the enclosing profile and all three angles vanish. The partner was the distinction that separated the contributions.

## 220.6. Reversible changes of reference

A common change of reference is a bijection preserving equality of the first answers in both directions and equality of the second answers in both directions. This is the substitution criterion of [Addendum 186, §2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L77-L101) applied separately to the two readings. Assume a family of such changes acts transitively, so any alternative can be carried to any other.

**Proposition 220.2 (A single exchange of labels).** Let $Q$ be obtained from $P$ by exchanging the distinct labels of two alternatives. If a former class splits and common changes of reference act transitively, there are exactly four alternatives.

**Proof.** A split supplies two alternatives with equal first answers and unequal second answers. Carrying the first member to any alternative supplies such a pair in every former class. Only the two classes involved in the exchange can split. At either exchanged alternative the intersection of its old and new classes is a singleton. Transitivity carries that property to every alternative. Each former class splits across the two available new labels, and both intersections are singletons. $\square$

The exchange defining $Q$ and the subsequent changes of reference preserving both partitions have different roles.

**Proposition 220.3 (Binary completion).** Suppose two variable binary readings define different partitions of a common domain on which reversible changes of reference act transitively. All four joint answers occur, and the sets of realizations of any two answers are in bijection. Up to naming, agreement is the unique binary reading that distinguishes the two answers within every row and every column.

**Proof.** Some pair agrees in the first answer and differs in the second. Otherwise the second reading would factor through the first and the two nonconstant binary partitions would coincide. Carry one member of the pair to each of the two first classes. Its partner must remain in that class and have the other second answer. This supplies all four cells. A bijection taking one representative to another maps their entire cells bijectively.

A binary reading separating every row and column must alternate around the square. Even when a cell has several realizations, all must take the answer opposite to that of a fixed realization in the adjacent cell. The two possible namings give agreement and its complement. Every common reversible change permutes the two names of each original reading, so equal agreement answers remain equal after any such change. $\square$

## 220.7. The missing orbital comparison

For the counts $u,v,w,z$ in the order of equation (218.20), define the three signed comparisons

$$
\begin{aligned}
R&=u+v-w-z,\\
C&=u-v+w-z,\\
D&=u-v-w+z.
\end{aligned}
\qquad (220.9)
$$

An exchange preserving the two margins has the form

$$
(u,v,w,z)\longmapsto(u+k,v-k,w-k,z+k).
\qquad (220.10)
$$

Nonnegativity requires $-\min(u,z)\le k\le\min(v,w)$. The exchange preserves $R,C$ and changes $D$ by $4k$.

| Joint counts | Total | $R$ | $C$ | $D$ |
|:---|---:|---:|---:|---:|
| $(4,0,0,4)$ | 8 | 0 | 0 | 8 |
| $(0,4,4,0)$ | 8 | 0 | 0 | $-8$ |

For one realization the two binary answers determine whether they agree. Across an ensemble the separate totals lose that correspondence. The third comparison restores it. The algebra assigns no equality to the powers dissipated by the tidal terms.

## 220.8. Selection of the number of contributions

In [Part I, §5.1.3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-i.md#L2845-L2861), recursive replacement changes the identity of the count at the receiving boundary. The number of retained contributions depends on the classification specified there.

For any positive integer $n$ let $L=2n+1$ and admit all ordered comparisons of distinct places on a cycle of length $L$. Classify a comparison by the smaller cyclic separation $j=1,\ldots,n$. Each class has $2L$ realizations and can be counted as one in a further comparison. Retaining the unordered endpoints supplies $L$ labels per class, each occurring twice. The classes have disjoint label sets. Consequently

$$
Q_j=B_j=4L,\qquad T=4Ln,\qquad \cos^2\theta_j=1/n.
\qquad (220.11)
$$

Five, seven and nine places give two, three and four contributions respectively. The reversible comparison allows every positive $n$.

A different requirement appears in [Addendum 199, Theorems 199.2 and 199.4](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-199-what-does-pi-count-in-physics.md#L115-L231). For $d$ independent quadratic comparisons, omitting the mark of one available continuation gives a limiting count proportional to $s^{(d-1)/2}$. Replacing four equal thresholds by their sum while preserving the receiving count requires $2^{d-1}=4$, hence $d=3$. Omitting $k$ independent comparisons in the separable model instead gives $d=k+2$. Redistribution selects two retained comparisons.

To identify the resulting directions with three contribution profiles, suppose their signed coefficients vary independently in a common calibration and the comparison is $\|\sum_i t_i v_i\|^2$. For independent profiles its matrix $H_{ij}=v_i\cdot v_j$ is positive definite. Theorem 199.4 then makes independence of the projected count at a fixed positive threshold from the choice of unit reference direction equivalent to $H=\alpha I$, $\alpha>0$. This is precisely equality of the three internal agreement counts with zero cross-agreement.

## 220.9. Conclusion

Two separate readings admit three ways for distinct joint answers to differ. In the smallest exchange preserving every partner count, each change retains exactly one of the first answer, the second answer and their agreement. The three associated profiles attain the common angular bound of Addendum 219.

The converse requires specifying which replacements remain available and which label survives the change. A single missing joint answer can escape the angular test. Erasing the partner in every comparison can reduce all three angles to zero.

A further question concerns the independent changes of an ensemble with these four joint answers. The two separate counts can remain fixed while the correspondence changes. The geometry of that change is developed in [Addendum 221](../../Addendum221/text/addendum-221-why-three-dimensions.md).

## Formal verification

The accompanying Lean 4.19.0 project contains 54 public theorems and five private helpers. The proofs concern finite classifications and arithmetic comparisons under the stated hypotheses.

| Result | Lean modules |
|:---|:---|
| Incidence balance, one loss and the two possible exchanges | Trade, Limits |
| Four answers, profiles, cleared angular equality, erasure of the partner and the orbital exchange | Pairs |
| Local square bound and equality after summation | Balance |
| Row bound, size obstruction and small class patterns | Sharp |
| Transitive single exchange and unique binary completion | Exchange, Triad |
| Six alternatives and the arithmetic consequence of threshold redistribution | Limits |

The independent enumeration on two through eight alternatives gives six extremal ordered pairs of partitions on four alternatives under local balance. Removing that condition adds six on three alternatives. It also checks the cyclic examples for one through forty separation classes. The identification of the partitions from the incidence counts, the general cyclic family, the angular evaluation and the correspondence with physical comparisons are developed in the text.
