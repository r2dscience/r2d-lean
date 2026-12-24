---
r2d_id: "addendum-195"
title: "R²D Addendum 195 — What Does the Hopf Fibration Count?"
subtitle: "Enclosing compatibility, recursive replacement, and the origin of topological winding"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 195
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-23"
revision_date: "2026-12-23"
canon_revision: "2026-09-25"
approval_date: "2026-12-23"
promotion_basis: "explicit_author_authorization_2026-12-23"
---

**Josh E. Baker** · December 23, 2026  
**Status** Author-approved for canon publication

**I have three clocks. I cover the third. How many readings of the first two can now replace one another?**

In [Addendum 192, Section 192.1](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-192-when-do-two-rulers-count-as-one.html) I counted the substitutions admitted when two readings became One. Here I keep the answer that makes them One and ask what I can compare with a third recurrence.

## 195.1 How many substitutions did I permit?

Each clock has four positions, counted in the same direction. I call the clocks $A$, $B$ and $R$. I can advance $A$ any number of places and ask whether it agrees with $B$. I have given neither clock a position relative to the room. When I uncover $R$, I can ask the same question of $R$ and $A$, and of $R$ and $B$.

| Reading | From $R$ to $A$ | From $R$ to $B$ | From $A$ to $B$ |
|:---:|:---:|:---:|:---:|
| I | 0 | 1 | 1 |
| II | 1 | 2 | 1 |
| III | 2 | 3 | 1 |
| IV | 3 | 0 | 1 |

Cover $R$. In every row one advance of $A$ gives agreement with $B$. Uncover $R$. One advance of $R$ gives agreement with $A$ in row II alone.

**Lemma.** On a clock with $K\geq 2$ places let $a,b$ be the delays from $R$ to $A,B$. The complete answers to the permitted tests of $A$ against $B$ agree for two pairs exactly when the pairs differ by a common shift.

$$
a+j=b \quad\Longleftrightarrow\quad j=b-a=d\quad\text{in }\mathbb Z/K\mathbb Z.
\qquad (195.1)
$$

**Proof.** The test at $j=d$ separates this delay from every other delay. If $b'-a'=b-a$, then $u=a'-a$ gives $(a',b')=(a+u,b+u)$. Conversely a common shift cancels in (195.1). $\square$

The table gives one of four possible delays. Each delay has four rows. For each of the sixteen pairs I now have three others that can take its place. I have admitted forty-eight ordered substitutions. I have moved no hand.

## 195.2 What did I retain when I counted One?

The answer “one place” tells me what to do to bring $A$ into agreement with $B$. It leaves open which of the four rows I will read against $R$. I can give the entire set of compatible answers without selecting one of them.

Write $G=\mathbb Z/K\mathbb Z$. For the delay $d$ that set is

$$
E_d=\{(a,a+d):a\in G\}.
\qquad (195.2)
$$

There are $K$ choices for the first entry. The second has already been determined by the enclosing comparison. Over the $K$ delays the number of new ordered substitutions between different pairs is $K^2(K-1)$.

**Theorem 195.1.** Let $s\geq 1$ labeled recurrences admit every joint assignment of marks relative to one further recurrence. Suppose two assignments give the same internal reading exactly when all their pairwise delays agree. There are $K^{s-1}$ complete internal readings. Each has exactly $K$ extensions to the further reference.

**Proof.** Write $D_{ij}$ for the delay from $i$ to $j$. Compatibility through an intermediate recurrence requires

$$
D_{ij}+D_{jh}=D_{ih}.
\qquad (195.3)
$$

Choose a role $p$. The diagonal entry $D_{pp}$ is zero. The remaining $s-1$ entries of its row determine the table, since $D_{ij}=D_{pj}-D_{pi}$. Every such row gives a compatible table. For a fixed table choose the mark $x_p$ of $p$ against the further reference. Every mark is now $x_i=x_p+D_{pi}$. All $K$ choices work, and two different choices differ already at $p$. $\square$

| Occupied roles | Readings against $R$ | Internal readings | Extensions of each |
|:---:|:---:|:---:|:---:|
| 1 | 4 | 1 | 4 |
| 2 | 16 | 4 | 4 |
| 3 | 64 | 16 | 4 |
| 4 | 256 | 64 | 4 |

I used the substitution test of [Addendum 186, Theorem 186.2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html) twice. If comparison with $R$ had remained available throughout, the four rows of Section 195.1 could never have replaced one another. Uncovering $R$ changes the boundary. The answer I carried across it does not recover a previously selected row.

## 195.3 Which mark can I keep?

I have so far covered only the reference. Now let one of the two roles be absent. When $B$ is absent, asking how far $B$ lies from $R$ has ceased to be a permitted comparison. The mark of $A$ against $R$ remains available.

| Occupied roles | With $R$ | Without $R$ |
|:---|:---:|:---:|
| $A$ | $a$ | $A$ alone |
| $A$ and $B$ | $(a,b)$ | $d=b-a$ |
| $B$ | $b$ | $B$ alone |

At every reading in the last column there are $K$ extensions. Where $A$ is available I can label all of them by $a$. Where $B$ is available I can label all of them by $b$. Where both are available the two labels refer to the same extension precisely when

$$
b=a+d.
\qquad (195.4)
$$

Hold $a=0$ and take $d$ once around the four positions, including the return. The successive labels $b$ are $0,1,2,3,0$. The last step counts as one forward step. Four forward steps on this clock count as one turn.

**What permitted me to count the last step?** I kept the successive positions of an ordered recurrence as in [Addendum 72, Sections 10–29](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-072-closure-phase-occurs-before-complex-amplitude.html). If I keep only the labels at the marks, multiplication by $1+K$ gives the same answers as multiplication by one. The marks alone cannot tell me how many turns I inserted between visits.

Even before I connect the marks I can test a proposed common origin. On an even clock let $u=K/2$. Suppose a rule $f$ for choosing a mark treats $A$ and $B$ alike and shifts with their common shift. Then

$$
f(0,u)=f(u,0)=f(0,u)+u.
\qquad (195.5)
$$

The first equality exchanges the two entries. The second advances both by half a turn. They contradict $u\ne0$. If I allow the roles different privileges, I can always select $a$ while $A$ is present. I still have to say what becomes of that choice when $A$ is absent.

## 195.4 What does the Hopf fibration count?

I now give the comparison a continuous representation. For $K\geq3$ I place mark $j$ at $j/K$ turns. I join each position to its successor by one edge and realize each edge as an interval. The edges close to form a circle. For two occupied roles I use the product of the two cycles. Each square can be divided along the diagonal that advances both marks together. On that diagonal the delay is constant. On each triangle all three readings $a,b,d$ extend linearly in turns after unwrapping the adjacent marks.

Write $\mathbb T=\mathbb R/\mathbb Z$. Let $e(a)=\exp(2\pi i a)$ and let $t$ run from zero to one. I use $t$ to specify the participation of $B$, with $A$ alone at zero and $B$ alone at one. This interpolation is an additional choice of representation.

With $R$ available, start with $[0,1]\times\mathbb T^2$. At zero discard $b$. At one discard $a$. Without $R$, start with $[0,1]\times\mathbb T$ and discard $d$ at each end. The two ends remain distinguishable. The first construction is the join of the two circles. The second is the suspension of the delay circle.

**Theorem 195.2.** In this realization the map that forgets the common reference is the complex Hopf fibration. Its fibers consist exactly of the common rotations of the occupied marks.

$$
S^1\ \hookrightarrow\ S^3\ \xrightarrow{\,H\,}\ S^2.
$$

**Proof.** Give the two spaces the respective coordinates

$$
\begin{aligned}
(z_A,z_B)&=\big(\sqrt{1-t}\,e(a),\sqrt t\,e(b)\big),\\
(w,h)&=\big(2\sqrt{t(1-t)}\,e(d),1-2t\big).
\end{aligned}
\qquad (195.6)
$$

Both have unit norm. In the first, $|z_B|^2$ gives $t$ and each nonzero entry gives its mark. In the second, the height gives $t$ and the direction of $w$ gives $d$ away from the poles. These continuous bijections from compact quotients to the Hausdorff spheres $S^3$ and $S^2$ are homeomorphisms. Substitution of (195.1) gives

$$
H(z_A,z_B)=\big(2\overline{z_A}z_B,\ |z_A|^2-|z_B|^2\big).
\qquad (195.7)
$$

Two pairs over the same point have equal shares and differ by one common phase. At either pole the surviving entry has unit magnitude and supplies the entire circle. Using $a$ as local coordinate wherever $A$ is present and $b$ wherever $B$ is present gives local products with transition (195.4). $\square$

The $K$ rows above one delay in (195.2) occupy $K$ specified places on a circle. Filling the edges and admitting intermediate shares are the steps that make the fiber continuous. The square roots in (195.6) give sphere coordinates. I have used no probability postulate.

## 195.5 Why does the label turn once?

With $A$ available I can choose the extension $a=0$. With $B$ available I can choose $b=0$. Each choice works on a disk that includes one pole. Can I change the two choices so that they agree everywhere on the equator?

Each choice extending over a disk has zero boundary winding. On the equator the labels of a common choice have to satisfy $b(d)=a(d)+d$. Their windings would differ by one. Thus the internal reading admits no continuous selection of one extension over the entire sphere. I have given the two roles different privileges and the obstruction remains.

To ask whether some other comparison would do, glue two disk products with circle coordinates $x,y$ along their common equator by

$$
y=x+kd,\qquad k\in\mathbb Z.
\qquad (195.8)
$$

Call the resulting circle bundle $P_k$. I label the equator by the same $d$ on both sides. The comparison in (195.4) has $k=1$. A reversal of the equatorial orientation reverses the sign. The absolute first Chern number is $|k|$.

Every principal circle bundle on the sphere admits this description. A general transition adds a circle function $h(d)$ of degree $k$. The difference $h(d)-kd$ has a periodic real lift. Extend the lift over a disk by multiplying by the radial fraction. A change of the origin on that disk removes the difference.

| Transition | Turns | Extensions over each point | Continuous global choice |
|:---|:---:|:---:|:---:|
| $y=x$ | 0 | A circle | Yes |
| $y=x+d$ | 1 | A circle | No |
| $y=x+2d$ | 2 | A circle | No |

In [*Helmholtz to Hopf Fibration*, Section 5](https://philarchive.org/archive/NIEFHT#page=9), J. L. Nielsen considers a sphere and identifies the case of first Chern number one. I can ask a separate counting question. What comparison distinguishes the second row of this table from the third?

Counting the marks above a single point gives the same answer in all three rows. Even the failure to choose one mark continuously leaves the last two rows available. I must ask what survives a change of reference.

## 195.6 Would three turns do as well?

Let $T(d)$ be the change of label when I change reference through a delay $d$. Suppose one continuous rule applies at every resolution and depends only on that delay. Changing through an intermediate recurrence or going directly to the last recurrence must give the same answer. By (195.3),

$$
T(u+v)=T(u)+T(v),\qquad u,v\in\mathbb T.
\qquad (195.9)
$$

**Theorem 195.3.** Such a rule distinguishes every pair of different delays on every finite cyclic clock if and only if $T(d)=d$ for all $d$ or $T(d)=-d$ for all $d$.

**Proof.** Lift $T([s])$ continuously to real turns $f(s)$ with $f(0)=0$, where $[s]$ denotes reduction modulo one. Then $f(s+t)-f(s)-f(t)$ is continuous, integer valued and zero at the origin. It vanishes throughout the connected plane. Continuous additivity gives $f(s)=ks$ and $k=f(1)$ is an integer since $[1]=[0]$.

On $K$ positions the label $j$ becomes $kj$ modulo $K$. If $k=0$, two positions already suffice to show failure. If $|k|\geq2$, take $K=|k|$. Every position then gives zero. Either unit sign preserves all distinctions. $\square$

Take $k=3$. I give the positions in order starting with zero.

| Positions | Labels after tripling | Distinguishable labels |
|:---:|:---|:---:|
| 2 | $0,1$ | 2 |
| 3 | $0,0,0$ | 1 |
| 4 | $0,3,2,1$ | 4 |
| 8 | $0,3,6,1,4,7,2,5$ | 8 |

However often I double a two-position clock, tripling remains invertible because three is relatively prime to every power of two. One three-position comparison detects the loss.

I required the change of label itself to distinguish the delays. If I also give the receiver the original delay, the pair $(d,T(d))$ distinguishes them even when $T$ is constant. Preserving a comparison somewhere in a record and preserving it in the change of reference are different requirements.

I next remove the requirement that the record supply any single mark at all.

## 195.7 Can I keep both answers?

Let the exact mark of $A$ against $R$ be $a$, in turns. Give me only the record $x=2a$ modulo one. I can recover two possible marks of $A$. They lie half a turn apart. Use $b=a+d$ when I change to $B$. Its record is $y=2b=x+2d$. The records therefore belong to $P_2$.

| Unwrapped value of $x$ | First mark of $A$ | Second mark of $A$ |
|:---:|:---:|:---:|
| $0$ | $0$ | $1/2$ |
| $1/4$ | $1/8$ | $5/8$ |
| $1/2$ | $1/4$ | $3/4$ |
| $3/4$ | $3/8$ | $7/8$ |
| $1$ | $1/2$ | $0$ |

In the last row I have the first record again. Each column ends at the other's starting mark. I can carry the pair continuously around the circle without giving either column a permanent identity.

Could some other assignment give one exact mark everywhere? I will permit the assignment to depend on the entire record, including the point on the sphere. I will even permit an answer that would fail to reproduce $x$ upon doubling. Each must be a possible extension of the same internal comparison. For an exact extension its local labels must still obey (195.4). A failure under this weaker test rules out every continuous inverse of the original doubling.

**Definition.** Say that $P_k$ admits $r$ readings in $P_\ell$ if every point of $P_k$ is assigned an unordered collection of exactly $r>0$ points in $P_\ell$ above the same base point, continuously over the whole record space. Each entry counts once. Repetitions are allowed. I take the topology on collections from ordered $r$-tuples by identifying permutations.

I write this condition as $C(k,\ell;r)$. The base point specifies the shares and, where both roles are present, their delay. The input label changes by $kd$ and **each** output label changes by $\ell d$. For a complete comparison with $R$ the target has $\ell=1$. I have left $\ell$ free so that I can test what the result owes to the particular question asked of the record.

The $K$ of Section 195.1 counts positions on a clock. The $r$ here counts readings assigned to one record. I can double the number of positions on a clock without requiring its record to supply two answers.

## 195.8 Which multiplicities are possible?

**Theorem 195.4.** For integers $k,\ell$ and a positive integer $r$,

$$
C(k,\ell;r)\quad\Longleftrightarrow\quad k\mid r\ell.
\qquad (195.10)
$$

The criterion is unchanged if all $r$ readings are required to be distinct.

**Proof.** On each disk add the $r$ output marks in turns modulo one. Call the totals $F_A$ and $F_B$. Addition is continuous on ordered tuples and independent of their order. It is therefore continuous on the unordered collections, including at coincidences. On the equator,

$$
F_B(d,x+kd)=F_A(d,x)+r\ell d.
\qquad (195.11)
$$

Fix $x=0$. The loop $F_A(d,0)$ bounds a disk, so the right side winds $r\ell$ times. On the left, contract the base circle to the center of the $B$ disk while retaining the fiber argument $kd$. If the total at that center winds $m$ times in one turn of its fiber argument, the left side winds $km$ times. Thus

$$
km=r\ell.
\qquad (195.12)
$$

I used the winding of the total. An individual choice can end at the starting mark of another choice, as it did in the table in Section 195.7.

Conversely, given an integer $m$ satisfying (195.12), use the following collection in each disk, writing $x$ for its local input coordinate lifted to real turns.

$$
\left\{\left[\frac{mx+j}{r}\right]:j=0,\ldots,r-1\right\}.
\qquad (195.13)
$$

An increase of $x$ by one permutes the entries by $j\mapsto j+m$ modulo $r$. They therefore give a continuous unordered collection on the circle. Replacing $x$ by $x+kd$ adds $mkd/r=\ell d$ to every entry. Hence the collections agree across the equator. The entries are all distinct since two different indices differ by a nonzero integer of magnitude less than $r$. $\square$

For the record in Section 195.7, $2m=r$. Two answers suffice. One answer is impossible even with the additional freedom I allowed. The obstruction survives any continuous reassignment over the same base.

## 195.9 How many marks must a record carry?

**Corollary 195.1.** For $k\ne0$, the least positive size that $P_k$ can carry in $P_\ell$ is

$$
D(k,\ell)=\frac{|k|}{\gcd(|k|,|\ell|)}.
\qquad (195.14)
$$

Every positive multiple of this number works. For $k=0$, a positive finite size is possible exactly when $\ell=0$.

**Proof.** Divide $|k|$ and $|\ell|$ by their greatest common divisor. The quotients are coprime, so the first divides $r$ times the second exactly when it divides $r$. For $k=0$, (195.12) gives $r\ell=0$. $\square$

| Record winding $k$ | Required winding $\ell$ | Least size | First three sizes |
|:---:|:---:|:---:|:---|
| 6 | 1 | 6 | 6, 12, 18 |
| 6 | 2 | 3 | 3, 6, 9 |
| 6 | 3 | 2 | 2, 4, 6 |
| 6 | 5 | 6 | 6, 12, 18 |
| 6 | 6 | 1 | 1, 2, 3 |

I have changed no record in this table. I have changed what I require it to supply. For the complete reference comparison $D(k,1)=|k|$. The rows for one and five show why the minimum alone cannot tell me which question I asked.

**Corollary 195.2.** Let $r,s$ be coprime positive integers. The same $P_k$ admits both sizes in $P_\ell$ exactly when $k\mid\ell$. For exact reference extensions this is equivalent to $|k|=1$.

**Proof.** A common divisor of $r\ell$ and $s\ell$ divides $\ell$ by Bézout's identity. The converse follows by multiplication. For consecutive sizes the two equations $km=r$ and $kn=r+1$ for exact extensions give $k(n-m)=1$. $\square$

Two and three suffice. Two and four leave $|k|=2$ available, as does any further succession of doublings starting at two. In Section 195.6 doubling the clock failed to expose three turns. Here doubling the collection fails to exclude two.

A comparison that accepts arbitrary sizes in its own target need not have unit winding. Every $P_k$ admits every size in $P_k$. The requirement that the extensions answer the original question against $R$ is essential.

## 195.10 What survives the return?

Start with the two-turn record $x=2a$. I first ask for the exact mark and then record twice that mark. The least number of answers in the first comparison is two. The least number in the second comparison is one per mark. How many answers have I carried back?

| Starting record | Two exact marks | Recorded again | Distinct final records |
|:---:|:---:|:---:|:---:|
| $0$ | $0,\ 1/2$ | $0,\ 0$ | 1 |
| $1/2$ | $1/4,\ 3/4$ | $1/2,\ 1/2$ | 1 |

There are two ways to give the same answer. A boundary that retains both ways records their multiplicity. A boundary that distinguishes only the returned record counts One. I can make the latter comparison directly without ever choosing a square root.

**Theorem 195.5.** Suppose $C(k,\ell;r)$ and $C(\ell,j;s)$ hold. Then $C(k,j;rs)$ holds. For $k,\ell\ne0$,

$$
D(k,j)\mid D(k,\ell)\,D(\ell,j).
\qquad (195.15)
$$

Equality need not hold.

**Proof.** The first rule gives $k\mid r\ell$. The second gives $\ell\mid sj$. Therefore $k\mid rsj$ and Theorem 195.4 gives the claimed size. Apply Corollary 195.1 to the two least sizes. In the table,

$$
D(2,2)=1,\qquad D(2,1)D(1,2)=2.
\qquad (195.16)
$$

This proves strict inequality. $\square$

Section 195.8 permits a different rule with two distinct final readings. That existence result does not oblige the particular return in the table to separate its two ways. In that return I applied the same doubling to both exact marks.

I can now state precisely what I multiplied. I counted each first answer together with each permitted second answer. If the receiving comparison allows one such continuation to replace another, the number of distinguishable answers can fall. This is the distinction between permitted continuations and their multiplicities in [Addendum 186, Section 186.4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html).

## 195.11 Can I replace a count with a weight?

Suppose I give the receiver only the internal comparison $q$. Can I assign it a fixed positive finite number of exact extensions continuously?

If I could, I could do the same from $P_0=S^2\times\mathbb T$ by ignoring its extra circle label. But $0\mid r$ fails for every positive $r$. The obstruction to a single choice in Section 195.5 extends to every fixed finite number of equally counted choices.

Now let $s_A(q)$ choose the extension $a=0$ wherever $A$ is present. Let $s_B(q)$ choose $b=0$ wherever $B$ is present. Put a unit point mass at each chosen reading and vary the weights with the share $t$ from Section 195.4.

$$
\mu_q=(1-t)\,\delta_{s_A(q)}+t\,\delta_{s_B(q)}.
\qquad (195.17)
$$

Omit the term with zero weight at either pole. For every continuous real test $f$ on the space of extensions I obtain

$$
\int f\,d\mu_q=(1-t)f(s_A(q))+t f(s_B(q)).
\qquad (195.18)
$$

The test is bounded on the compact total space. As either mark ceases to be defined, its coefficient tends to zero. The answer to every such test is continuous. Thus even the unmarked comparison admits this continuously varying distribution.

At the equator the weights are equal. As I approach either pole, one answer loses its entire weight. In Theorem 195.4 I required a fixed number of entries and counted each once. Coincident entries still contribute separately to (195.11). The operation in (195.17) has no such obligation.

The enclosing tests also matter before any continuous representation. On an even clock, suppose I ask only whether the delay is even. I can add delays repeatedly and retain an exact answer to that question using parity alone. On the four-position clock the delays one and three now count together. Advancing $A$ once and asking for exact agreement distinguishes them immediately.

Recursive replacement permits both specifications. I must identify the receiving question before I can say what any replacement must preserve.

## 195.12 Area before radius

Return to the four rows in Section 195.1. I know how far to advance $A$ to reach $B$. I have no answer to the question of which row I will read against $R$. Yet I can specify every row that can give the answer I retained.

I can do the same with any number of occupied roles. With $n$ available roles, suppose I permit every set of shares $t_i\geq0$ summing to one and discard the mark of each absent role. The coordinates $z_i=\sqrt{t_i}\,e(a_i)$ then give the unit sphere in $\mathbb C^n$. Removing the common reference identifies precisely the common phases, giving

$$
S^1\longrightarrow S^{2n-1}\longrightarrow\mathbb{CP}^{\,n-1}.
\qquad (195.19)
$$

Two roles give the first nontrivial case. I needed no length to decide whether row I could replace row IV. I needed the complete relation between the two marks to decide how changing one local reference to the other would count a turn.

The [distinction in Addendum 167, Section 167.5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-167-multiplicity-before-geometry.html) matters here. The finite comparison fixes the allowed substitutions. The ordered edges and the continuous participation of the two roles specify the representation. Identifying a particular physical system with this comparison requires evidence for those choices.

**What does the Hopf fibration count?** For two roles, a point on the receiving sphere gives one complete internal reading. The circle above it gives every way that One can stand in relation to one further recurrence. If I advance the delay one place while holding the first mark fixed, agreement requires the second mark to advance one place. That is the origin of the single turn.

### Sources and formal verification

[Milnor, *Construction of Universal Bundles, II*, Sections 2–3](https://uregina.ca/~franklam/Math527/Milnor_Universal2.pdf) gives the join construction. [Calegari, *3-Manifolds*, Chapter 0, Proposition 3.2](https://math.uchicago.edu/~dannyc/books/3manifolds/3_manifolds_chapter_0.pdf#page=27) treats the integer classification. [Martynchuk, Broer and Efstathiou, Appendix B](https://doi.org/10.1007/s00220-019-03578-2) compute the Hopf transition. [Morton, *Symmetric products of the circle*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/symmetric-products-of-the-circle/5A1713AD57F0398EFBCDC904A4D00864) treats unordered circle readings.

The accompanying Lean project checks the finite counts, the coordinate map and its fibers, the clock test, both directions of (195.10), and the least sizes and their composition. It derives (195.12) from continuous collections in the two charts. The identification of the geometric quotients, the variable weights and the extension to $n$ roles are given here. The proof guide states the boundary of each formal result.
