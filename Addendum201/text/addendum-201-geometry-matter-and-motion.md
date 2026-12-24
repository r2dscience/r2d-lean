---
r2d_id: "addendum-201"
title: "R²D Addendum 201 — Geometry, Matter, and Motion"
subtitle: "Three Readings of One Enclosing Multiplicity"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 201
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-24"
promotion_basis: "explicit_author_authorization_2026-12-24"
date: "2026-12-24"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 24, 2026  
**Status:** Author-approved for canon publication

**I have covered five realizations and left the counts in view. Can I tell how many places are occupied in each realization? Can I tell which place is occupied in the first?**

In [Addendum 199](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html) I counted a reading once whenever at least one compatible continuation supplied it. Here I keep the counts of the continuations. I ask how much of the enclosing relationship I can recover from them.

## 201.1. Where are the five places?

Five marks $A,B,C,D,E$ can be light or dark. I record which pairs agree. Reversing every color preserves the complete reading. I give each of five admitted relative readings one count. The entry $D_{ij}$ tells me in how many of the five readings marks $i$ and $j$ differ.

| Mark | A | B | C | D | E |
|:---|---:|---:|---:|---:|---:|
| A | 0 | 4 | 2 | 2 | 4 |
| B | 4 | 0 | 4 | 2 | 2 |
| C | 2 | 4 | 0 | 4 | 2 |
| D | 2 | 2 | 4 | 0 | 4 |
| E | 4 | 2 | 2 | 4 | 0 |

I printed the names in alphabetical order. Permuting the rows and corresponding columns would preserve every count. The five pairs with four differences give me the order

$$
AB,\quad BC,\quad CD,\quad DE,\quad EA.
\qquad (201.1)
$$

Can all five pairs differ together? If I begin with $A$ light and reverse the color five times, I return to $A$ dark. At least one pair must agree.

Each pair in (201.1) agrees once. I have five agreements to distribute among five possible wholes, each of which requires at least one. **Each whole has exactly one agreement on the cycle.**

I call the pair carrying that agreement the occupied place. The five equal multiplicities alone would have given me no order. The counts of agreement between named marks give me both the order and the occupied count. I still cannot tell which place is occupied in the first reading under the cover.

## 201.2. How nearly can incompatible answers agree with the whole?

Let $I$ consist of $n\geq3$ distinguishable marks. Each native possibility $q\in\Omega$ gives signs $x_i(q)\in\{-1,1\}$. Let $M=|\Omega|>0$. Different native possibilities can give the same relative reading.

For an unordered pair $e=ij$ prescribe an answer $b_e$. Agreement has sign $+1$ and disagreement has sign $-1$. Count an exception when $x_i(q)x_j(q)\ne b_e$. Write

$$
a_e(q)=\frac{1-b_e x_i(q)x_j(q)}{2},\qquad
m_e=\sum_{q\in\Omega}a_e(q).
\qquad (201.2)
$$

**Theorem 201.1 (sharp bound on compatible pair counts).** Let $E$ be a set of distinct unordered pairs of different marks whose prescribed answers no binary assignment can satisfy together. If each answer holds in at least a fraction $p$ of the native possibilities, then

$$
p\leq 1-\frac1n.
\qquad (201.3)
$$

At equality $E$ forms one cycle through all $n$ marks, and

$$
\sum_{e\in E}a_e(q)=1\quad(q\in\Omega),\qquad
n m_e=M\quad(e\in E).
\qquad (201.4)
$$

**Proof.** The product of the actual pair signs around a cycle is one. If the prescribed product were one on every cycle, I could choose a sign in each connected component and propagate it along paths. Two paths could never require different signs at the same mark. Thus there is a simple cycle $C$ of length $L$ with prescribed product $-1$.

Every whole contributes an exception on $C$. Counting by wholes and then by pairs gives

$$
M\leq\sum_{e\in C}m_e\leq L(1-p)M\leq n(1-p)M.
\qquad (201.5)
$$

Equality at the bound gives $L=n$ and both conclusions in (201.4) on $C$. Any extra edge would divide $C$ into two shorter cycles. Their prescribed products multiply to $-1$. One would contradict (201.5). $\square$

The bound is attained for every $n$. Prescribe agreement along a chain of $n-1$ pairs and disagreement at closure. Reverse just one prescribed answer in turn. Each corrected list has product one and specifies a unique relative reading. Counting those $n$ readings once gives (201.4).

## 201.3. Which changes preserve the occupied count?

I uncover the five readings. I name a representative by its two dark marks. The complementary three dark marks give the same pair answers.

| Reading | $AC$ | $AD$ | $BD$ | $BE$ | $CE$ |
|:---|:---:|:---:|:---:|:---:|:---:|
| Occupied place | $DE$ | $BC$ | $EA$ | $CD$ | $AB$ |

Begin with $AC$ dark. Reverse $E$. The dark marks are now $ACE$, which give the reading $BD$. The agreement has changed from $DE$ to $EA$. If I cover $E$, these two readings become indistinguishable.

**Theorem 201.2 (elementary redistribution).** Under equality in Theorem 201.1, two distinct relative readings become equal on hiding one mark if and only if their occupied pairs meet at that mark. Each occupied place has exactly two such alternatives. These comparisons minimize the positive number of changed pair answers.

**Proof.** Once I specify the exceptional pair, the answers around the entire cycle are known. Fixing the color of one mark determines the rest. The two choices of that color give the same relative reading. Equation (201.4) assures me that each location occurs in the admitted family.

Two readings equal on hiding $i$ have representatives agreeing everywhere except at $i$. Reversing $i$ changes the answers on the two incident edges of the cycle. If one was exceptional, the other becomes exceptional. Otherwise the original exception remains and two more appear. Only the first change preserves (201.4). The two endpoints of the occupied pair give different alternatives.

If the representatives differ at $h$ marks, each changed pair has one mark among the $h$ and the other among the remaining $n-h$. For $0<h<n$ the count is

$$
h(n-h)=n-1+(h-1)(n-h-1).
\qquad (201.6)
$$

The minimum occurs precisely at $h=1$ or $h=n-1$. A simultaneous reversal identifies these comparisons. $\square$

In [Addendum 145, §145.10](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-145-propagation-as-enclosing-constraint-and-recursive-replacement.html) I supplied a periodic network, a single asymmetric classification and neighboring exchanges. The pair counts here recover all three at the stated comparison. Nothing yet specifies that a change occurs.

## 201.4. What can return while a change survives?

In [Addendum 171, §171.2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-171-what-counts-as-one-replacement.html) I required every mark to reverse over a complete passage. Here I ask what such a passage would require of the occupied relationship.

Index the occupied places cyclically. The cut between $i$ and $i+1$ is the mark they share. Choose an orientation for reporting counts. For any ordered record of elementary changes let $f_i$ count forward crossings of cut $i$ and $r_i$ the reverse crossings. Put

$$
J_i=f_i-r_i,\qquad u_i=\min(f_i,r_i).
\qquad (201.7)
$$

**Theorem 201.3 (complete reversal and circulation).** Let $a_i^0$ and $a_i^1$ be the initial and final occupancy indicators at place $i$. Then

$$
a_i^1-a_i^0=J_{i-1}-J_i.
\qquad (201.8)
$$

When the occupied relationship returns, all $J_i$ equal a common integer $J$. Every subordinate mark reverses if and only if $J$ is odd.

**Proof.** An arrival adds one to the occupied count at a place. A departure removes one. Adding over the record cancels all intermediate readings and gives (201.8). At return its left side vanishes at each place. The mark at cut $i$ has reversed $f_i+r_i$ times. This has the parity of $f_i-r_i=J$. $\square$

**Corollary 201.3.1.** Count one occurrence at the departure place of each elementary change. Let $v_i$ be this count and $L$ the length of the closed record. Then

$$
v_i=|J|+u_{i-1}+u_i,\qquad
L=n|J|+2\sum_i u_i.
\qquad (201.9)
$$

Indeed $v_i=f_i+r_{i-1}$. Each opposed pair contributes one departure at either end of its cut. The remaining $|J|$ crossings have the same orientation at every cut.

A complete reversal visits every place. Its shortest realization takes $n$ changes, visits each place once and maintains one orientation. Both orientations attain the bound. Complete coverage follows here from the reversal requirement even when I allow a longer record with reversals of direction.

## 201.5. Did anything move if the occupancy is unchanged?

I begin and end with $DE$ occupied. Here are six records. A forward tour crosses the cuts $E,A,B,C,D$ in that order. I use $+$ for a step in the chosen direction and $-$ for the reverse.

| Record | Changes | $J$ | Colors at return |
|:---|---:|---:|:---|
| No change | 0 | 0 | Restored |
| One change and its reverse | 2 | 0 | Restored |
| One tour | 5 | $1$ | Reversed |
| Opposite tour | 5 | $-1$ | Reversed |
| One tour with a return along one edge | 7 | $1$ | Reversed |
| Two tours in the same direction | 10 | $2$ | Restored |

For the seven-change record take $+,+,+,-,+,+,+$. The extra changes increase the occurrence counts at $AB$ and $BC$. They leave $J$ unchanged. A record of the starting and ending colors does not distinguish two complete forward tours from no change.

Given the complete list of occupancy differences, how much of the crossing count do I still lack? For two records with the same differences, subtraction of (201.8) gives

$$
J_i-J'_i=J_{i-1}-J'_{i-1}\qquad\text{for every }i.
\qquad (201.10)
$$

One signed count at any cut fixes all the others. The counts $u_i$ of opposed crossings remain separate. I can insert a crossing and its reverse without changing a single $J_i$. For example, at $AB$ I can cross $B$, arrive at $BC$, and cross back. I add two departures and no net passage.

In [Addendum 116, §116.8](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-116-conservation-before-transport.html) balanced arrival and departure allowed steady transport. In the present comparison, an additional observation establishes when transport is necessary. If the pair reading returns and I find the opposite color at even one mark, every color has reversed. Equation (201.8) and Theorem 201.3 then require a nonzero signed count at every cut.

This also specifies what would be lost by identifying motion with a difference between two occupancy distributions. Those two distributions give the differences of the signed crossing counts. The common circulation cancels in every such difference.

## 201.6. What counts as one change after replacement?

I cover $E$ during the forward tour. Read the same six entries twice.

| Comparison | Start | 1 | 2 | 3 | 4 | Return |
|:---|:---:|:---:|:---:|:---:|:---:|:---:|
| Five marks | $DE$ | $EA$ | $AB$ | $BC$ | $CD$ | $DE$ |
| Four marks | $DA$ | $DA$ | $AB$ | $BC$ | $CD$ | $DA$ |

The first two entries in the second row are identical. I count two fine departures from within $DA$ and one visible departure from $DA$. At either of the first two readings exactly one place is occupied.

**Theorem 201.4 (occupancy and circulation under replacement).** Keep any $k\geq3$ marks. Write $A_j$ for the arc of fine places between consecutive retained marks, $g_j=|A_j|$, and $m_i$ for the native multiplicity at fine place $i$. The coarse target, indicator and inherited count are

$$
b'_j=\prod_{i\in A_j}b_i,\qquad
a'_j(q)=\sum_{i\in A_j}a_i(q),\qquad
m'_j=\sum_{i\in A_j}m_i .
\qquad (201.11)
$$

Every permitted reading has one occupied coarse place. Each retained cut has its original signed crossing count. A shortest complete reversal projects to a shortest complete reversal after consecutive equal readings are counted once. For that record,

$$
\sum_{i\in A_j}v_i=g_j,\qquad v'_j=1,\qquad \sum_jg_j=n.
\qquad (201.12)
$$

**Proof.** Multiply the actual pair signs along the arc. Each interior mark occurs twice and contributes one. The remaining product compares the two retained endpoints. It differs from the coarse target precisely if the fine exception lies in the arc. Summing over native possibilities gives the third identity in (201.11).

A fine crossing either remains internal or crosses a retained cut with its direction unchanged. In a shortest reversal every fine cut is crossed once. The $k$ surviving crossings therefore give a reversal of length $k$. Equation (201.9) gives (201.12). Further replacement multiplies the same signs and sums the same counts over unions of consecutive arcs. $\square$

If the fine intervals carry equal residence weight, the fraction at $DA$ is $2/5$. Its visible departure fraction is $1/4$. Neither fraction specifies a duration in seconds.

## 201.7. Can I recover the places when their multiplicities differ?

With $E$ covered I count four relative readings and five native possibilities. Cover $D$ as well. The arc from $C$ to $A$ now carries three of the five possibilities. Its target is disagreement, the product of three negative signs. Yet $C$ and $A$ agree three times. The more frequent answer would give me the wrong target.

Let the columns of $X$ be sign readings $x(q)$ with positive rational weights $w_q$. An integer weight counts native possibilities. I may combine identical relative readings by adding their weights. With $M=\sum_q w_q$, define

$$
H=X\operatorname{diag}(w)X^{\mathsf T},\qquad
H_{ij}=M-2D_{ij},\qquad H_{ii}=M.
\qquad (201.13)
$$

Every column reversal leaves $H$ unchanged. For three marks $a,i,j$ the count with $x_a x_i=s$ and $x_a x_j=t$, where $s,t\in\{-1,1\}$, is

$$
N_{aij}(s,t)=\frac{M+sH_{ai}+tH_{aj}+stH_{ij}}4.
\qquad (201.14)
$$

Multiply the two indicators $(1+s x_a x_i)/2$ and $(1+t x_a x_j)/2$ and sum with the native weights to obtain (201.14).

**Theorem 201.5 (recognition from the pair counts).** Let $n\geq3$ and let $H$ come from a nonempty family of joint binary readings as in (201.13). Then the following are equivalent.

1. The marks admit a cycle of target signs with product $-1$. Every reading has one exception and every location has positive weight.
2. $H$ is nonsingular. On every triple of marks at least one of the four counts (201.14) vanishes.
3. $H$ is nonsingular. The nonzero off-diagonal entries of $U=H^{-1}$ join the marks in one cycle. Each diagonal entry satisfies
   $$
   U_{ii}=\sum_{j\ne i}|U_{ij}|.
   \qquad (201.15)
   $$

In this case the pairs, their targets and the aggregate native multiplicities at their locations are uniquely determined. For each pair $e=ij$ on the cycle,

$$
b_e=-\operatorname{sgn}(U_{ij}),\qquad m_e=\frac{1}{4|U_{ij}|}.
\qquad (201.16)
$$

## 201.8. How does the inverse recover a count?

**Proof of Theorem 201.5, first and third conditions.** Choose an orientation for indexing the edges. For edge $e=ij$ let row $e$ of $B$ be

$$
B_e=\tfrac12(\mathbf e_i^{\mathsf T}-b_e\mathbf e_j^{\mathsf T}),
\qquad (201.17)
$$

where $\mathbf e_i$ is the coordinate unit vector. In a vector satisfying $By=0$, propagation around the complete cycle requires $y_i=-y_i$. Thus $B$ is invertible.

Under the first condition $Bx(q)$ has one nonzero entry of magnitude one. Summing the outer products of these columns gives

$$
BHB^{\mathsf T}=\operatorname{diag}(m_e),\qquad
H^{-1}=B^{\mathsf T}\operatorname{diag}(1/m_e)B .
\qquad (201.18)
$$

Each edge contributes $1/(4m_e)$ to the two diagonal entries of its endpoints and $-b_e/(4m_e)$ to their mutual entry. This proves the third condition and (201.16).

Conversely, use the signs in (201.16) to form $B$. Set $C_{ee}=4|U_{ij}|$ in a diagonal matrix $C$. The diagonal equality in (201.15) gives $U=B^{\mathsf T}CB$. Consequently $B$ is invertible. If the target product were positive, a consistent sign assignment would be a nonzero vector in its kernel. The product is therefore negative.

For each edge, reversing its target alone gives a consistent assignment. Choose its global sign so that applying $B$ gives the corresponding coordinate unit vector. Thus every entry of $B^{-1}$ has square one. The diagonal of $H=B^{-1}C^{-1}(B^{-1})^{\mathsf T}$ yields

$$
M=H_{ii}=\sum_e C_{ee}^{-1}
=\operatorname{tr}(BHB^{\mathsf T})
=\sum_q w_q\sum_e a_e(q).
\qquad (201.19)
$$

Every column requires at least one exception. Its weight is positive. Equality with the total weight forces one exception in every column, and the diagonal of $C^{-1}$ gives each location a positive weight.

The same count that gave one occupied place per reading in §201.1 now applies without equality of the location multiplicities.

## 201.9. Why do three marks suffice for each test?

**Proof of Theorem 201.5, second condition.** Suppose first that the cycle has one exception per reading. Retain any three marks. By (201.11) there are three possible locations for the projected exception. Of the four relative readings of those three marks exactly one is missing. Nonsingularity follows from (201.18).

Conversely, suppose $H$ is nonsingular and every triple omits at least one answer. Retain any $k\geq1$ marks. Choose one as reference. A relative reading gives a row of $k-1$ answers against it.

Deleting one of these columns can merge at most one pair of distinct rows. If two different shortened rows each had both continuations, choose another column on which those shortened rows differ. That column and the deleted column would give all four combinations against the reference. This contradicts the missing answer. Repeated deletion down to the single reference therefore gives at most $k$ relative readings on $k$ marks.

The reverse bound comes from the same table. By (201.13), $H$ is positive semidefinite. Nonsingularity makes it positive definite. The principal submatrix on the retained marks has rank $k$. Each distinct relative reading contributes a matrix of rank one, regardless of its weight. Hence

$$
\#\{\text{distinct relative readings on any }k\text{ marks}\}=k.
\qquad (201.20)
$$

In particular, there are $n$ distinct relative readings. Deleting any mark merges exactly two of them. Join those two readings by an edge bearing the name of the deleted mark. For $n\geq3$ the same two distinct readings cannot merge upon either of two different single deletions.

The resulting graph has $n$ vertices and $n$ edges and must contain a cycle. Along a simple cycle choose successive representatives that differ at the indicated mark alone. On return to the same relative reading the colors must all be restored or all reversed. Each edge label occurs only once. Thus every mark was used and the cycle includes every reading.

Take consecutive labels on this cycle. Their mutual answer changes at those two labels alone. It has one value at the vertex between them and the opposite value at all the others. Use the latter value as their target. Each reading now has one exceptional pair. The target product is $-1$ since the actual product is one. This proves the first condition. $\square$

## 201.10. What did the pair counts retain?

Return to §201.6. With $E$ covered, in the order $A,B,C,D$, the five native possibilities give

$$
H=\begin{pmatrix}
5&-3&1&1\\
-3&5&-3&1\\
1&-3&5&-3\\
1&1&-3&5
\end{pmatrix},\qquad
8H^{-1}=\begin{pmatrix}
3&2&0&-1\\
2&4&2&0\\
0&2&4&2\\
-1&0&2&3
\end{pmatrix}.
\qquad (201.21)
$$

I can now uncover the relationship without uncovering $E$. The two zeros above the diagonal exclude $AC$ and $BD$ as neighbors. The three positive off-diagonal entries above it give three targets of disagreement. The negative entry gives the target of agreement at $DA$.

| Pair | $AB$ | $BC$ | $CD$ | $DA$ |
|:---|:---:|:---:|:---:|:---:|
| Target sign | $-1$ | $-1$ | $-1$ | $+1$ |
| Native multiplicity of the exception | 1 | 1 | 1 | 2 |

For $AB$ I obtain $1/(4\cdot 2/8)=1$. For $DA$ I obtain $1/(4\cdot 1/8)=2$. At $DA$ the exceptional answer is now disagreement. Either $DE$ or $EA$ can have supplied the original agreement. Their common consequence is one coarse reading, with two compatible fine readings.

### Can two different enclosures give the same table?

Take nine marks. I represent a reading relative to its first mark by

$$
(1,x_1,-x_1,x_2,-x_2,x_3,-x_3,x_4,-x_4),\qquad x_i=\pm1.
\qquad (201.22)
$$

In the first family require $x_1x_2x_3x_4=1$. In the second require $x_1x_2x_3=1$ and permit either value of $x_4$. Each family has eight readings. Each opposite pair disagrees eight times. All other pairs disagree four times. The families give the same $H$. It is singular because opposite marks give opposite rows.

Begin with the four $x_i$ positive. Only the second family admits the change of $x_4$ alone. This is the reason for a recognition test. We need to know which enclosing distinctions survive the particular count we have retained.

## 201.11. What has been determined about matter?

My original question was whether an algorithm for matter could account for its own units. I have to say which unit the receiving boundary counts.

In §201.3 each whole has one exceptional neighboring agreement. It also has two marks in the smaller color class. Reversing $E$ in $AC$ changes the occupied agreement from $DE$ to $EA$. Both members of the smaller color class change as $AC$ becomes $BD$. Changing $AC$ to $AD$ instead replaces one member of the smaller class and changes the agreement from $DE$ to $BC$. The smallest comparison depends on the identity I preserve.

Let $z(q)$ denote the retained answer and $a(q)$ the occupancy I wish to identify. The compatible occupancies at $z_0$ are

$$
\mathcal A(z_0)=\{a(q):q\in\Omega,\ z(q)=z_0\}.
\qquad (201.23)
$$

The observation determines the occupancy exactly when this set has one member. In §201.1 the total is fixed. The location becomes fixed if I am also told that $D$ and $E$ agree. Either orientation of a shortest reversal remains available.

For a change I must ask which two readings occur together in one admitted comparison. From $DE$ I can reach $EA$ or $CD$ in one elementary change. The position $AB$ is possible in its own right. It cannot follow $DE$ in one such change.

[Part I, §§3.3–3.5](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html) distinguishes possible count $W_i$, realized occurrence count $\nu_i$ and structural occupancy $c_i$. With positive occupancies, proportional occurrence realization and asymmetry-biased occupancy give

$$
\frac{c_k}{c_i}\ \approx\
\frac{\Theta_{+\mid k}}{\Theta_{+\mid i}}
\exp(-\Delta R_{i\to k}).
\qquad (201.24)
$$

Here $\Theta_{+\mid i}$ counts compatible enclosing realizations and $\Delta R$ is the productive retention difference. Equation (201.24) compares two classes within a specified realization. Equation (201.8) compares the occupancy of the same place at the two ends of a record. It applies also at zero occupancy.

In a shortest reversal the fine occurrence count within an arc equals the number of fine places there. Under the equal residence comparison of §201.6 this realizes the enclosing multiplicity ratio exactly. The longer records of §201.5 show why an arbitrary occurrence count cannot replace the structural occupancy in (201.24).

## 201.12. Area before radius

I began by covering the five realizations. Before uncovering one of them I could recover the five places, prove that one must be occupied, and determine which two changes from any occupied place preserve the whole at the smallest comparison. I could not name the occupied place.

I can also make the converse comparison. I uncover the initial and final occupied places and find them identical. A record of the color at one mark, reversed between those readings, tells me something that the two complete occupancy distributions have lost. There has been net circulation through every cut.

The possibility landscape supplies a geometry of distinguishable relationships. Persistent occupancy gives the structural comparison through which we identify matter. Ordered changes of that occupancy, read against a common enclosing reference, give the comparison through which we identify motion. The enclosing background supplies the physical ruler and clock. The count by itself selects neither the realized passage nor its duration. A material identification also requires the stable coupling discussed in [Part IV, §10.53](https://r2dscience.github.io/r2d-canon-publication/canon/part-iv.html).

In [Addendum 180](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-180-computation-and-recursive-replacement.html) I described computation as a reading of recursive replacement. Here the algorithm recovers the distinctions that the enclosing count preserves. The source of the count is the compatibility of the whole.

**The same enclosing relationship can determine what counts as a place, what counts as one at that place, and which changes preserve that One.**

### References and formal verification

R²D Parts I, II and IV. Addenda 116, 125, 145, 151–152, 167, 171, 180, 197–199. The signed-cycle argument in (201.5) uses the balance criterion reviewed by [Zaslavsky](https://people.math.binghamton.edu/zaslav/Oldcourses/510.S18/npc.pdf#page=2). For inequalities on a given cycle see [Araújo et al., Physical Review A 88, 022118 (2013)](https://doi.org/10.1103/PhysRevA.88.022118). Here every possibility assigns all marks jointly.

The accompanying Lean 4.19.0 development proves Theorems 201.1–201.5 for the specified finite comparisons, including exact rational weights in Theorem 201.5. It contains 123 public theorem declarations and 17 checked examples. Its index identifies the formal statements and their hypotheses. Independent enumeration checks 65,808 families, 5,120 weighted cases and 33,088 closed records. The realization postulates in (201.24), physical calibration and identification with matter remain separate from the finite proofs.
