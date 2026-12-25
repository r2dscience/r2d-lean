---
r2d_id: "addendum-207"
title: "R²D Addendum 207 — Occupancy Before Observation"
subtitle: "What can an observer read from a succession of closures?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 207
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-25"
promotion_basis: "explicit_author_authorization_2026-12-25"
date: "2026-12-25"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 25, 2026  
**Status:** Author-approved for canon publication

**I changed every triangle in a catalog of orbits. I left every pair of orbits exactly as you found it. I even left you the correct mean area. What did I change?**

## 207.1. Which three went together?

Give each of three bodies two possible orbits. At a common reading of the clock, each body is either one unit or two units from a common reference. Call the near reading $0$ and the far reading $1$. Read the three distances in directions a third of a turn apart, in the order $A,B,C$.

I give you two catalogs. Each entry specifies three complete orbits. Each column holds $A$ and $B$ fixed while $C$ changes.

| Total of the three digits | $AB=00$ | $AB=01$ | $AB=10$ | $AB=11$ |
|:---|---:|---:|---:|---:|
| Even | $000$ | $011$ | $101$ | $110$ |
| Odd | $001$ | $010$ | $100$ | $111$ |

Read the first two digits across either row. You have $00,01,10,11$, once each. Cover the first digit. You again have all four pairs, once each. Cover the middle digit. The same thing happens.

Now ask which orbit of $C$ went with the two near orbits of $A$ and $B$. The even catalog requires the near orbit. The odd catalog requires the far orbit. Every answer to the three-body question has changed.

You can have the entire timed path of each member of each pair. You can have every pair count to unlimited accuracy. You still have to ask **which pair readings belonged to one occurrence**.

## 207.2. What did I count when one thing happened?

In [Part I, §3.2.1](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html) I distinguish the number of ways a state can be realized, the number of times it is realized and the distribution of those occurrences among the states. These are multiplicity, occurrence and occupancy.

Let $U$ be the finite domain of compatible realizations and let $\pi_n:U\to I$ classify them at the receiving boundary. Let $E$ index the occurrences in one record and let $u_e$ be the realization at occurrence $e$. I can make three counts.

$$
W_{n,i}=|\pi_n^{-1}(i)|,\qquad
\nu=|E|,\qquad
c_i=|\{e\in E:\pi_n(u_e)=i\}|.
\qquad (207.1)
$$

I can specify $W_{n,i}$ before the first occurrence. At the end of the record $\sum_i c_i=\nu$. If $\nu>0$, $c_i/\nu$ gives the occupied fraction of the record. Counting possibilities once apiece and counting occurrences each time they are realized answer different questions.

**One myosin cycle.** One head completes a cycle. A second head can occupy the relationship the first relinquished. The count of completed cycles increases while the number of heads occupying that relationship remains the same. I have to specify whether I counted cycles or read the occupancy of the muscle at the two ends of the interval. See [Addendum 5, §§15–17 and 25](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-005-ensemble-replacement-occurs-before-muscle-scale-statehood.html).

**One registration.** Many subordinate closures can be compatible with one registration. A registration adds one mark to one detector class. Resetting the detector can require a further change. With the preparation and apparatus held fixed, a succession of marks makes a fringe readable. An empty place in my first ten readings tells me how often I occupied that class. It leaves open whether I could have occupied it. See [Addendum 81, §§31–41](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-081-repeated-subordinate-closure-occurs-before-quantum-interference.html) and [Addendum 99, §§5–6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-099-born-rule-consistency-without-primitive-quantum-causation.html).

**One orbit.** A completed return counts as One. Where in that One do I find the eccentricity? To measure it over the course of a single return I have already distinguished positions within the return and compared them against a reference. A common calibration across orbits requires a further comparison, as in [Addendum 40, §§20–23](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-040-keplerian-closure-occurs-before-gravitational-force.html).

**Possibility pulls occupancy.** The apparatus and its surroundings define which registrations are compatible. The occurrence occupies one of the available distinctions. What I can subsequently observe depends on the change that occurrence leaves in a receiving boundary.

In each case a closure can become one occurrence at the next boundary. Which of its distinctions can I still read there?

## 207.3. When does a reading survive replacement?

Suppose I give you the whole retained record $R(u)$ of an admissible realization $u$. You want to read $G(u)$. The realization here can itself be an entire history, an occupancy table or a family of compatible histories. I must say which of these I am replacing.

**Theorem 207.1 (The receiving distinction).** A reading $G$ survives replacement by $R$ precisely when

$$
R(u)=R(v)\quad\Longrightarrow\quad G(u)=G(v)
\qquad (207.2)
$$

for every admissible $u,v$. Equivalently, there is a function $d$ on the attained records for which $G=d\circ R$.

**Proof.** Substitute equal records into $d$. Conversely, assign to each attained record the value of $G$ at any one of its realizations. Equation (207.2) makes the assignment independent of the choice. $\square$

A calculation performed by the same rule on equal records gives equal answers. Copying a record $k$ times, $k>0$, preserves exactly its distinctions. One copy recovers the original and the original supplies all the copies.

**Corollary 207.1 (Occupied totals).** Give each $u$ a real reading $g(u)$ and let $w_u$ count its occurrences. Retain only the occupancy $\bar w$ of the receiving classes. For finite domains,

$$
\bar w_y=\sum_{R(u)=y}w_u,\qquad
S_g(w)=\sum_u w_u g(u).
\qquad (207.3)
$$

The retained occupancy determines $S_g$ for every nonnegative integer table $w$ exactly when $g$ satisfies (207.2).

**Proof.** If $g=d\circ R$, grouping the sum gives $S_g=\sum_y\bar w_y d(y)$. For the converse put the sole occurrence first at $u$, then at $v$. Equal records give the same retained occupancy. Equality of the two totals requires $g(u)=g(v)$. $\square$

The qualification *every table* matters. An enclosing relation can restrict the tables admitted together. Apply (207.2) to that restricted domain. A sum can then be fixed even when its individual terms remain unreadable.

This is the observational use of the replacement test in [Addendum 186, §2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html). To test a proposed geometry I hold the retained readings fixed and vary everything the enclosure still permits me to vary. **Which geometric comparisons change?**

## 207.4. How much did a second return add?

Return to the coins of [Addendum 179, §5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-179-the-three-body-problem.html). Begin with $N$ heads. Turn one coin to tails and turn it back. At the midpoint record $1$ if $A$ and $B$ disagree and $0$ if they agree. Each return begins and ends with the same $N$ heads.

Let every choice of coin be compatible with every preceding choice. Make $k$ returns. A history names the coin turned each time. A word records the answers about $A$ and $B$.

**Theorem 207.2 (Histories of a reading).** For two peers there is one word, all ones. For $N\geq3$ there are $2^k$ words. A specified word containing $j$ ones has

$$
W_{N,k}(w)=2^j(N-2)^{k-j}
\qquad (207.4)
$$

compatible histories. For $N\geq3$ write $\Theta$ for the history count and $W_{\rm words}$ for the number of words. The mean number of compatible extensions of a word to a history is

$$
e^P=\frac{\Theta}{W_{\rm words}}=\frac{N^k}{2^k}.
\qquad (207.5)
$$

**Proof.** Either $A$ or $B$ gives a one. Each other peer gives a zero. The admitted product of the choices at the specified places gives (207.4). Summing the fibers counts all $N^k$ histories once. Divide by the number of words. $\square$

| Peers | $00$ | $01$ | $10$ | $11$ | Histories | Mean per word |
|:---|---:|---:|---:|---:|---:|---:|
| Three | 1 | 2 | 2 | 4 | 9 | $9/4$ |
| Four | 4 | 4 | 4 | 4 | 16 | $4$ |

If I write the first answer down twice, I have only $00$ and $11$ available. If I admit a separate choice on the second return, I have all four words available. I can occupy $11$ in either experiment. From the occupied word alone, which experiment did I perform?

There are three integers here. $N$ counts peers. $k$ counts returns. Let $m$ count the binary places that can vary separately in the comparison. In the repetition of a single answer $m=1$. In (207.4), $m=k$ for $N\geq3$. For the second place to double the word count, each first answer must admit both second answers. This is the separate replacement condition of [Addendum 204](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html).

## 207.5. How accurately can I read π?

Now replace all the histories of each word with that word. Count each distinct word once. Compare two such words by asking whether they have the same number of ones. At $k=2$ the three totals have multiplicities $1,2,1$. Of the sixteen ordered pairs of words, $1+4+1=6$ agree in total.

**Theorem 207.3 (The same coefficient at every depth).** For $N\geq3$ and $k\geq1$ the fraction $c_k$ of agreements and the coefficient $\Pi_k$ of [Addendum 206, §1](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html) satisfy

$$
c_k=\frac{\sum_{j=0}^k\binom{k}{j}^2}{4^k}
=\frac{\binom{2k}{k}}{4^k},\qquad
\Pi_k=\frac{1}{k c_k^2}.
\qquad (207.6)
$$

The intervals below are nested and have the single common point $\pi$.

$$
L_k=\left(1-\frac{1}{4k}\right)\Pi_k
\ \leq\ \pi\ \leq\ \Pi_k .
\qquad (207.7)
$$

**Proof.** Complement the second word. Agreement now means that exactly $k$ of the $2k$ places are marked. This proves the count. Cancellation of factorials gives

$$
\Pi_k=\left(2+\frac1k\right)\prod_{j=1}^k\frac{4j^2}{4j^2-1},
\qquad
\frac{\Pi_{k+1}}{\Pi_k}=1-\frac{1}{(2k+1)^2}.
\qquad (207.8)
$$

The [Wallis product](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Real/Pi/Wallis.lean) tends to $\pi/2$. The upper end decreases and $L_{k+1}-L_k=\Pi_k/[4k(2k+1)^2]$ is positive. Both ends tend to $\pi$. $\square$

At two returns I obtain $[28/9,32/9]$ from each row of §207.4. At every later return the two intervals still agree. Yet the ratio of the two mean extension counts, four peers to three, grows as $(4/3)^k$.

I can see exactly where I lost that comparison. With three peers the four words have history counts $1,2,2,4$. Group the histories by their word totals and the counts become $1,4,4$. The fraction of agreeing pairs of histories is then $33/81$. At the word boundary I obtained $6/16$. Both calculations count every member of their own domain once.

**Even the entire sequence of comparisons that identifies π fails to identify the multiplicity replaced at the preceding boundary.**

The number is defined before either experiment. A succession of occupied returns makes a finer comparison readable only insofar as it sustains the requisite distinctions. Counting another return and refining the comparison are separate operations.

## 207.6. What did all the pairs leave out?

Go back to the orbits. I can realize each near and far alternative with a fully specified path. For example, take ellipses with a common focus, semimajor axis $3\ell/2$ and eccentricity $1/3$. Orient and time them so that at the reading each body is at its near or far apsis on its assigned ray. I have prescribed the paths. The enclosure specifies which triples can occur together. The clock gives the same phase reference throughout the catalog. It carries no label telling you which entries in separate lists went together.

For $N$ binary peers write $x=(x_1,\ldots,x_N)$ and $\epsilon_x=(-1)^{\sum_i x_i}$. Omit one peer by adding the two entries that differ there. Do this separately for every peer.

**Theorem 207.4 (The missing joint count).** Two real tables $w,v$ agree after every one-peer omission if and only if

$$
w_x-v_x=(w_0-v_0)\epsilon_x
\qquad (207.9)
$$

where $0$ denotes the all-zero assignment. On any such family containing two different tables, one additional total $\sum_x w_x g(x)$ distinguishes all its members exactly when

$$
\sum_x \epsilon_x g(x)\ne 0 .
\qquad (207.10)
$$

**Proof.** In the difference table each pair of entries combined by an omission adds to zero. Changing any one digit therefore reverses the sign. Start at zero and change the required digits. Conversely the signs cancel at every omission. Multiply (207.9) by $g(x)$ and sum. $\square$

If $g$ leaves even one peer out, the terms of (207.10) cancel in pairs. This includes every sum of separate pair readings for three peers.

For three peers give every cell of every pair the same count $m$. All even triples have one count $e$ and all odd triples one count $o$, with $e+o=m$. Indeed the count at $000$ fixes the count at every neighbor by subtraction from $m$. Continue one digit at a time. Every $e$ from zero through $m$ works.

**There are exactly $m+1$ joint tables.** At $m=1$ the two catalogs in §207.1 exhaust the possibilities. At $m=100$ the identical pair counts admit 101 different joint tables. The two extreme tables are still available. The pair fractions have acquired no power to distinguish them.

## 207.7. How much of the triangle survived?

Normalize the nonnegative tables to total one. Write $t$ for the occupied fraction of even assignments less the occupied fraction of odd assignments. For $N\geq1$, compare with the uniform table in (207.9). Uniform occupancy after every one-peer omission is equivalent to

$$
p_t(x)=\frac{1+t\epsilon_x}{2^N},\qquad
t=\sum_x\epsilon_x p_t(x),\qquad -1\leq t\leq1 .
\qquad (207.11)
$$

There are equally many even and odd assignments. The uniform term therefore contributes zero to the signed sum, while $\epsilon_x^2=1$ makes the second term contribute $t$. Requiring both weights to be nonnegative gives the two endpoints.

For the integer tables of §207.6 with $m>0$, $t=(2e-m)/m$. The full real interval describes normalized weights. A finite record occupies the indicated discrete values.

Measure distances in units of $\ell$. For the three radial readings $x,y,z\in\{1,2\}$ write the vertices as $(x,0)$, $(-y/2,\sqrt3\,y/2)$ and $(-z/2,-\sqrt3\,z/2)$. Half the absolute determinant of the two edges gives the area in units of $\ell^2$.

$$
A=\frac{\sqrt3}{4}C,\qquad C=xy+yz+zx .
\qquad (207.12)
$$

| Far readings | 0 | 1 | 2 | 3 |
|:---|---:|---:|---:|---:|
| $C$ | 3 | 5 | 8 | 12 |
| Fraction of occurrences | $(1+t)/8$ | $3(1-t)/8$ | $3(1+t)/8$ | $(1-t)/8$ |

**Theorem 207.5 (Area and occupied area distribution).** Each of the two original catalogs excludes every area admitted by the other. They have the same mean area. Throughout (207.11) for three peers,

$$
\langle A\rangle=\frac{27\sqrt3}{16},\quad
\langle A^2\rangle=\frac{2520-108t}{256},\quad
V=\operatorname{Var}(A)=\frac{333-108t}{256}.
\qquad (207.13)
$$

**Proof.** At $t=1$ the four scores are $3,8,8,8$. At $t=-1$ they are $5,5,5,12$. Both sum to 27. Their squares sum to 201 and 219. The table weights these catalogs by $(1+t)/2$ and $(1-t)/2$. Apply (207.12) and subtract the square of the mean. $\square$

Each term of $C$ belongs to a pair. In $C^2$ I meet $2xy^2z$. Suddenly I need to know which $x$ and $z$ went with the **same** $y$.

## 207.8. What would I have to retain?

Place two clocks beside the catalogs of $AB$ and $BC$. Let the same occurrence carry one mark into both records. Retain the association of the two entries at that mark. The number of linked entries is

$$
H\big((a,b),(b,c)\big)=w(a,b,c).
\qquad (207.14)
$$

Reading the linked table gives every triple count back. Matching on the value $b$ alone permits both original catalogs. A common clock works when its readings still distinguish the occurrences to be joined. This is the common occurrence required in [Addendum 197](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-197-what-counts-as-one-event.html).

There is a more economical answer. Suppose I want the distribution of the areas in §207.7. I can discard the links as soon as I add the square of each joint area to a running total. Given the count, (207.13) gives

$$
t=\frac{2520-256\langle A^2\rangle}{108}.
\qquad (207.15)
$$

This one additional number determines the distribution. The alternating sum for $C^2$ is $201-219=-18$, so the test in (207.10) succeeds. Squaring the mean area after replacement gives the same number in every catalog. **When I form the square matters.**

At the two extremes one joint area tells me which catalog I have. In a mixture it tells me the parity of that occurrence. To recover the occupied proportions I need the total over the record.

**Theorem 207.6 (The cost of the lost association).** From the pair catalogs alone the best possible guaranteed absolute error in estimating the standard deviation of $A$ is $3/16$. The unique estimate attaining it is $9/8$.

**Proof.** For any quantity ranging between attained endpoints $l,h$, the greatest possible error of a proposed value $q$ is

$$
\max(|q-l|,|q-h|)=\frac{h-l}{2}+
\left|q-\frac{h+l}{2}\right|.
\qquad (207.16)
$$

Every intermediate value is at most this far away. The midpoint alone minimizes the expression. By (207.13) the extreme standard deviations are $15/16$ and $21/16$. Substitute them. $\square$

A repeat of the same pair catalogs cannot reduce this error. A single additional total formed while the three readings still belong together removes it.

## 207.9. Does the loss itself require uncertainty?

Consider the operation $J$ that exchanges near and far at every place. I use *reversal* for this exchange of marks. The time order of the occurrences stays fixed. It changes the parity according to

$$
\epsilon_{Jx}=(-1)^N\epsilon_x .
\qquad (207.17)
$$

Three exchanges reverse the distinction the pair records lost. Four preserve the distinction the three-peer records lost. We can ask how much of an occupancy can be compared with its reversal.

Let $h(a,b)$ be the common weight assigned to two nonnegative integer counts under exchange. Require symmetry, $h(a,a)=a$ and multiplication when two comparisons can be made independently.

**Theorem 207.7 (Common weight).** These requirements and nonnegativity select $h(a,b)=\sqrt{ab}$.

**Proof.** Combine the comparison with its exchange. Then $h(a,b)^2=h(a,b)h(b,a)=h(ab,ba)=ab$. The nonnegative root satisfies all three requirements. $\square$

The smaller count is also symmetric and agrees on equal counts. Compare $(1,2)$ with $(2,1)$. The product of the smaller counts is one. The smaller count after multiplication is two. Thus the choice to admit independent products changes which common weight I can use.

For weights $n_x$ of total $T>0$ define $B_J=T^{-1}\sum_x\sqrt{n_x n_{Jx}}$. When $N$ is odd, orient each reversal pair with the even member first. Call their respective weights $a_i,b_i$. Then

$$
t=\frac{\sum_i(a_i-b_i)}{T},\qquad
B_J=\frac{2\sum_i\sqrt{a_i b_i}}{T}.
\qquad (207.18)
$$

**Theorem 207.8 (Exact deficit).** With the sum over ordered pairs,

$$
1-t^2-B_J^2=\frac{2}{T^2}\sum_{i,j}
\left(\sqrt{a_i b_j}-\sqrt{a_j b_i}\right)^2 .
\qquad (207.19)
$$

**Proof.** Expand the squares. After multiplication by $T^2$ both sides give $4(\sum_i a_i)(\sum_i b_i)-4(\sum_i\sqrt{a_i b_i})^2$. Equality $t^2+B_J^2=1$ holds precisely when $a_i b_j=a_j b_i$ throughout. $\square$

In (207.11) the weights are constant within each parity. For odd $N$, $B_J=\sqrt{1-t^2}$. For even $N$, every assignment meets its own weight and $B_J=1$, whatever the value of $t$.

## 207.10. What is a signed reversal reading?

A catalog lets me calculate $B_J$. To obtain a second sign I must specify how the two members of a reversal pair can enter a common comparison. Give pair $i$ a signed contribution $s_i$ with

$$
s_i^2\leq a_i b_i,\qquad f=\frac{2\sum_i s_i}{T}.
\qquad (207.20)
$$

Then $|f|\leq B_J$. When all these contributions can vary freely within their bounds, every value in that interval is attained. For $B_J>0$ take $s_i=(f/B_J)\sqrt{a_i b_i}$. For $B_J=0$ take every $s_i=0$. For odd $N$, (207.19) now gives $t^2+f^2\leq1$.

What admits the signed comparison in a quantum reading? Prepare the same ensemble for two experiments. In one read the product of the local $Z$ signs. In the other read the product of the local $X$ signs. The single-place $Z$ assigns $+1$ to zero and $-1$ to one. The single-place $X$ exchanges the two basis vectors. I read its sign by comparing their symmetric and antisymmetric combinations. In the basis labeled by the binary assignments the two products act on $v$ as follows.

$$
(Pv)_x=\epsilon_x v_x,\qquad (Fv)_x=v_{Jx},\qquad
FP=(-1)^N PF .
\qquad (207.21)
$$

Here $P=Z^{\otimes N}$ and $F=X^{\otimes N}$. Each squares to the identity. To measure $f$ I average the product of the $X$ signs over the second preparation. Simply interchanging the digits of a recorded list gives me $Jx$ and leaves $f$ unread.

Write $K$ for a real symmetric matrix of trace one with $v^{\mathsf T}Kv\geq0$ for every real $v$. These two readings have means

$$
t=\sum_x\epsilon_x K_{xx},\qquad f=\sum_x K_{x,Jx}.
\qquad (207.22)
$$

Take $a_i,b_i$ from the two diagonal entries of a reversal pair and $s_i$ from their common off-diagonal entry. Positivity on the pair requires $a_i r^2+2s_i r+b_i\geq0$ for every real $r$. Minimize at $-s_i/a_i$ if $a_i>0$. If $a_i=0$ the linear term must vanish. This proves (207.20) with $T=1$.

The real part of a complex density matrix preserves both means and is positive on real vectors. Conversely a real symmetric positive matrix is positive on complex vectors by separating the real and imaginary parts. The real calculation therefore gives the whole range of these two means.

## 207.11. Repeat the experiment with four peers

Give the observer the results of every experiment confined to a proper subset of the peers. Require all these smaller states to be maximally mixed. On omitting one peer, the reduced matrix must be $I/2^{N-1}$. Further omissions give the remaining smaller states.

**Theorem 207.9 (Two joint readings with all smaller readings fixed).** For $N\geq2$ the exact set of attainable means is

$$
\begin{array}{ll}
t^2+f^2\leq1 & \text{for odd }N,\\
|t|\leq1,\quad |f|\leq1 & \text{for even }N .
\end{array}
\qquad (207.23)
$$

**Proof.** Both signs have means in $[-1,1]$. For odd $N$ the preceding argument also gives the disk bound. To realize every allowed point let $D=2^N$, put $K_{xx}=(1+t\epsilon_x)/D$ and set

$$
K_{x,Jx}=\begin{cases}
f/D & N\ \text{odd},\\
f(1+t\epsilon_x)/D & N\ \text{even}.
\end{cases}
\qquad (207.24)
$$

Set all remaining entries to zero. The two parities occur equally often. The trace is one and (207.22) gives the prescribed means. Each reversal pair forms a separate symmetric block. Both diagonal entries are nonnegative. The determinant multiplied by $D^2$ is $1-t^2-f^2$ for odd $N$ and $(1+t\epsilon_x)^2(1-f^2)$ for even $N$. Thus each block is positive semidefinite, including at zero weights.

Omitting one peer retains only matrix entries with matching digits there and sums over that common digit. Every reversal entry disappears. The two diagonal terms sum to $2/D$. This proves the required equality of all smaller readings. $\square$

The variance of a sign of mean $t$ is $1-t^2$. The least sum of the two variances is therefore one for three peers and zero for four. At four I can have **both signs certain**, $t=f=1$, while every smaller state remains maximally mixed.

The odd bound is the two-sign case of [Wehner and Winter, Lemma 2](https://arxiv.org/pdf/0710.1185). The disk and square also arise by projecting the correlation regions in [Cianciaruso, Bromley and Adesso, Fig. 1 and Appendix B](https://arxiv.org/pdf/1507.01600) onto these two coordinates. Here the fourth peer lets me keep the loss under replacement and change what reversal does to the lost distinction.

## 207.12. Can a reversal tell me the spread of the areas?

Use the three-peer preparation of §207.11. On the $Z$ reading give each binary triple the triangle score (207.12). The diagonal weights define the distribution of the score. Every pair has the fractions of §207.7. In a separate experiment on that preparation read $F$. How much of the distribution can I recover if you give me just the smaller states and $f$?

**Theorem 207.10 (Area variance at a fixed reversal).** The value $V$ of the area variance is compatible with the reading $f$ exactly when

$$
\left(\frac{333-256V}{108}\right)^2+f^2\leq1 .
\qquad (207.25)
$$

At $|f|\leq1$ the smallest guaranteed absolute error in estimating $V$ and the unique estimate achieving it are

$$
d(f)=\frac{27}{64}\sqrt{1-f^2},\qquad
q=\frac{333}{256}.
\qquad (207.26)
$$

**Proof.** Solve (207.13) for $t$ and substitute into (207.23). The construction (207.24) attains every value in the resulting interval $[q-d(f),q+d(f)]$. By (207.16) a proposed value $q'$ has worst error $d(f)+|q'-q|$. $\square$

| Mean reversal | Admissible mean parity | Least guaranteed error in $V$ |
|:---|:---|---:|
| $0$ | $[-1,1]$ | $27/64$ |
| $3/5$ | $[-4/5,4/5]$ | $27/80$ |
| $1$ or $-1$ | $\{0\}$ | $0$ |

At $f=1$ the observer knows the variance exactly. Equation (207.23) forces $t=0$. All eight triples have equal weight. The four areas still occur in the proportions $1:3:3:1$. I have learned the distribution while leaving open which area I will read at the next occurrence.

At $t=1$ the first catalog is certain. I can still read either of two areas. The reversal has mean zero and variance one.

The score assigns a geometric reading to a binary outcome. A measurement of orbital distances alone supplies no signed comparison (207.20). To apply (207.25) to another system I must identify an operation there that sustains the same joint readings.

## 207.13. What did the observer observe?

The three-body and quantum questions share the test (207.2). A complete record at one boundary can leave a joint distinction unresolved at another. The four-peer experiment decides how much that fact explains. Losing a joint distinction leaves both a disk and a square possible. **What the comparison does to the distinction decides between them.**

In the two calibrated mean coordinates the disk has area $\pi$ and the square has area four. Both coordinates are dimensionless. The angle between two spatial directions played no part in (207.23). The third-turn directions in §207.7 entered when I asked for a particular reading of the occupied triples.

Count each allowed pair of means once on a grid of spacing $1/r$. For odd $N$ count the second coordinates at each allowed first coordinate. For even $N$ every pair is allowed.

$$
D_r=\sum_{j=-r}^r\left(2\left\lfloor\sqrt{r^2-j^2}\right\rfloor+1\right),
\qquad S_r=(2r+1)^2 .
\qquad (207.27)
$$

| $r$ | $D_r/r^2$ | $S_r/r^2$ |
|---:|---:|---:|
| 10 | 3.170000 | 4.410000 |
| 100 | 3.141700 | 4.040100 |
| 1,000 | 3.141549 | 4.004001 |

After division by $r^2$ these are area sums for the two domains. Their boundaries have area zero, so the grid sums converge to the stated areas. Here I refine a comparison between two means. The number of peers stays fixed.

### Where does the unit of action enter?

A position and momentum comparison requires a calibrated translation, as in [Part IV, §§7.37–38](https://r2dscience.github.io/r2d-canon-publication/canon/part-iv.html) and [Addendum 75, §§52–64](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-075-boundary-preserving-translation-occurs-before-quantum-momentum.html). On a common invariant domain where the derivatives and products exist, impose

$$
T(a)=e^{-ia\hat p/\hbar},\qquad
T(a)^\dagger\hat x T(a)=\hat x+aI .
\qquad (207.28)
$$

Differentiate at zero to obtain $[\hat x,\hat p]=i\hbar I$. Cauchy–Schwarz on the two centered vectors bounds the absolute imaginary part of their inner product by $\Delta x\,\Delta p$, giving $\Delta x\,\Delta p\geq\hbar/2$. On a nonempty finite matrix space the trace of a commutator vanishes. The proposed right side of the commutator has nonzero trace. The translation and its action scale are additional physical identifications.

## 207.14. Which three went together?

I changed which orbits occupied one joint relationship. I left the individual paths intact. The mean area survived. The spread changed. A record of membership in the same occurrence settled the question.

This gives me a test for a proposed enclosing geometry. Choose the comparison I am claiming to observe. Hold fixed everything that the receiving boundary retains. Can I replace the joint occupancy and change that comparison? If I can, the record leaves that part of the geometry open. If I cannot, the comparison has survived.

The number of returns by itself cannot answer this question. In [Addendum 185, §3](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html) I fixed the capacity of the receiving boundary. In [Addendum 201, §5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-201-geometry-matter-and-motion.html) occupancy could return while a circulation survived. Here the intermediate readings can survive separately and still lose their association. The path of each body was specified throughout. The indeterminacy entered when I tried to read the enclosing relationship from the separate paths.

A spot on a screen tells me where the screen changed. A succession of spots makes a pattern readable. Joining the spots into the path of one continuously identifiable subordinate would require the very association that the registrations leave open. See [Addendum 130, §§5–6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-130-closure-recorded-occurrence-and-the-quantum-readability-horizon.html). In the orbit example I gave you that much for each body at the outset. Even then you needed one more relationship.

As an observer I read a change retained in my own organization, as in [Addendum 193](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-193-experience-is-retained-closure.html). Nature constrains the possibilities I can occupy. That constraint can change what I retain before I ask what I have seen.

In [Addendum 206](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html) I counted $\pi$ before I drew the circle. Now let nature occupy the multiplicity. The repeated orbit creates the enclosing geometry. The ellipse is our geometric metaphor for the occupied relationship. What I can read of it depends on what survives the next replacement.

**Multiplicity precedes occupancy. Occupancy precedes observation.**

### Formal verification

Lean checks the replacement and occupancy tests, the history counts and Wallis bounds, the binary catalogs, linked recovery, the triangle determinant, moments and sharp errors. It proves the reversal identities, both attainable regions for positive real symmetric states with fixed one-peer omissions, the conditional variance interval, the finite grid counts and the finite trace obstruction. The complex interpretation, grid limit, continuous translation argument and physical readings are given in the text.
