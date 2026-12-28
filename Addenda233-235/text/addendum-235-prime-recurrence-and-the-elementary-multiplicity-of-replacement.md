---
r2d_id: "addendum-235"
title: "R²D Addendum 235 — Prime Recurrence and the Elementary Multiplicity of Replacement"
subtitle: "One Prime per Level of Completion"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 235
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

A prime enters a recurrent count in two ways. It gives the number of compatible extensions when a new prime power is reached. It also gives the least number of distinct records for a nonconstant comparison of the changes hidden from the earlier counts, under the joining and rotation conditions stated below. We identify the two sets of answers by a single displacement. Requiring a further level of completion multiplies the necessary number of records by the same prime.

### A difference the previous counts miss

Arrange four places in a circle. Give each place one realization and give one place an extra. In table A put the extra at 0. In B put it at 2. The even and odd totals agree. On six places we can make two tables agree both by twos and by threes.

![Four places give the difference 1, 0, −1, 0. Six give 1, 0, −1, −1, 0, 1. Both differences have zero totals at each proper divisor.](figures/addenda-233-235/two-moves.png)

Multiply each change by its position and sum. On four places the sum is $-2$, or 2 modulo 4. On six it is $0+5-2-3=0$. Moving the common origin adds the same offset to each position. The changes sum to zero so the offset cancels modulo the cycle length.

The four-place difference survives this comparison. The six-place difference disappears. To see the significance we must first specify what a later replacement is allowed to do with the difference.

## 235.1. Addition comes from joining passages

An enclosure supplies $n\ge2$ cyclic positions and the realizations counted at each. For every proper positive divisor $d$ of $n$, retain the totals by remainder modulo $d$. Include the overall total, corresponding to $d=1$.

Write $L_n$ for the integer differences $x$ of two multiplicity tables agreeing on those earlier counts. Thus

$$
\sum_{j=0}^{n/d-1}x_{i+jd}=0\quad(0\le i<d,\ d\mid n,\ d<n).
\qquad (235.1)
$$

Subtractions record changes in multiplicity. They require no negative multiplicities. Any such difference is realized by its positive and negative parts. Any finite sequence of changes can be accommodated by starting with sufficiently large counts at every place. This argument allows the total to vary between comparisons.

### The comparison at the join

Going from $v$ to $w$, then from $w$ to $u$, gives $(w-v)+(u-w)=u-v$. Suppose the answer required at completion is $T(x)$ and every $t\in L_n$ is admitted as an ending. The entire row a beginning must answer for is

$$
P_x(t)=T(x+t).
$$

**Theorem 235.1.** Equal rows remain equal after any common addition. The rows themselves have a well-defined addition. If turning both parts together leaves completion unchanged, rotation acts on the rows.

**Proof.** After a change $z$ compare the original rows at $z+t$. All endings are available. Consequently either input to a sum can be replaced by another with the same row. Equality of rows means exactly that $x-y$ is a period of $T$, since we may replace $t$ by $t-y$. The periods form a subgroup. For the last claim rotate the common ending with the beginning. Rotation permutes all endings. $\square$

The final response $T$ can be a single yes or no. The additive structure belongs to the classes of beginnings. It follows from the composition of net changes and access to the common endings. Merely repeating a question does not supply these conditions.

## 235.2. Turning the beginning alone

Let $S$ change the origin by one place, $(Sx)_i=x_{i+1}$ with cyclic indices. Put $\Delta=I-S$ and abbreviate $L_n$ to $L$.

On four places let $x=(1,0,-1,0)$. The ending $-x$ restores the original table. Replacing the beginning by $Sx$ while leaving the ending alone fails. Turning both together still restores the table. The ending can carry a relative reference without an absolute origin.

Now require that the beginning can turn alone without changing any answer. For each $y$, the rows of $y$ and $Sy$ agree. By Theorem 235.1 the periods contain every $y-Sy$. The most discriminating classification under this stronger condition is therefore $L/\Delta L$. Two changes share a class when their difference is $\Delta y$ for some $y\in L$.

**Theorem 235.2.** The complete invariant of these classes is

$$
M(x)=\sum_{i=0}^{n-1}i\,x_i\pmod n.
\qquad (235.2)
$$

**Proof.** The sum of $x$ is zero, so translating positions leaves $M$ unchanged modulo $n$. Thus $M(\Delta y)=0$. Conversely suppose $M(x)=0$. Set $U_0=0$ and $U_i=-\sum_{j<i}x_j$. Then $U_n=0$, $\Delta U=x$ and

$$
\sum_{i=0}^{n-1} U_i
=-\sum_{j=0}^{n-1}(n-1-j)x_j
=\sum_{j=0}^{n-1}j x_j.
$$

The mean of $U$ is an integer. Subtract it to obtain $y$ with total zero and $\Delta y=x$. At a retained divisor $d$, the successive remainder totals of $y$ have differences equal to the corresponding totals of $x$. These vanish. The $d$ totals are equal and sum to zero, so each vanishes. Hence $y\in L$. Apply this argument to the difference of any two changes. $\square$

For instance, on four places $x=(1,0,-1,0)$ gives $U=(0,-1,-1,0)$. Its mean is $-1/2$. Subtracting the mean gives half-integers. Doubling $x$ removes the obstruction. On six places $x=(1,0,-1,-1,0,1)$ gives $U=(0,-1,-1,0,1,1)$. Its mean is already zero.

Completeness is relative to the stated comparison. $M$ need not recover either table. On six places it can miss every difference allowed by (235.1).

## 235.3. The same answers as a joint recurrence

Let $m$ be the least common multiple of the proper positive divisors of $n$. For any $x\in L$, collecting (235.2) by remainders modulo $d$ shows that $M(x)$ is divisible by every such $d$. Conversely move one realization from 0 to any multiple of $m$. All the earlier totals are preserved. The displacement is just that multiple.

**Theorem 235.3.** Put $R_j=\operatorname{lcm}(1,\ldots,j)$. The possible position sums are exactly the displacements between compatible extensions of a fixed joint reading of counters $1,\ldots,n-1$ to counter $n$. Their number is

$$
h(n)=[L:\Delta L]=\frac{n}{m}=\frac{R_n}{R_{n-1}}.
\qquad (235.3)
$$

**Proof.** Two joint readings agree at every earlier length exactly when their difference is a multiple of $R_{n-1}$. Modulo $n$ these multiples give precisely the multiples of $\gcd(n,R_{n-1})$. This gcd equals $m$. Every proper divisor occurs earlier, and every $\gcd(n,j)$ for $j<n$ is a proper divisor. The lcm formula for $R_n$ gives the last equality. $\square$

![The attainable residues are equally spaced. For lengths two through twelve their counts are 2, 3, 2, 5, 1, 7, 2, 3, 1, 11 and 1.](figures/addenda-233-235/weight.png)

For $n=p^k$ with $p$ prime and $k\ge1$, $m=p^{k-1}$, hence $h(n)=p$. If two distinct primes $p,q$ divide $n$, the lcm of $n/p$ and $n/q$ is $n$, hence $h(n)=1$.

[Addendum 203, Theorem 203.5](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-203-primes-before-arithmetic-entropy.md#L144-L185) counted compatible extensions. We have identified an actual map from hidden changes to those displacements. The two counts agree because we can assign each class its displacement and realize each displacement by a transfer.

## 235.4. The least nonconstant comparison

Take $n=p^k$, $k\ge1$. Call a classification compatible here when equal labels stay equal after adding a common change and after a common rotation. Allow the rotation to permute labels. We have relaxed the requirement that each beginning can turn alone.

**Theorem 235.4.** Every nonconstant compatible classification needs at least $p$ labels. The minimum is attained. Every classification attaining it makes exactly the same identifications as $M$.

**Proof.** A rotation acts on the classes. Its order divides $p^k$. If it moves a class, the orbit contains at least $p$ classes. The class of the zero change is fixed and lies outside that orbit. Such a classification therefore needs at least $p+1$ labels.

If every class is fixed, §235.2 applies. The classification factors through the $p$ displacements in §235.3. Adding a common change preserves equality, so identifying two different displacements would identify their nonzero difference with zero. Every nonzero element generates this cyclic group of prime size. All classes would merge. Thus a nonconstant classification retains exactly those $p$ distinctions. The label $M$ attains the bound. $\square$

### A single terminal question attains the bound

Ask whether $M(x+t)=0$. The ending $-x$ gives yes for the beginning $x$. It gives no for any beginning with a different displacement. This one binary test requires all $p$ rows, and those rows suffice.

For $n=3$, the three displacement labels of Addendum 234 attain the minimum. Its four parity labels satisfy the same stability conditions. A turn cycles the nonzero parity patterns and leaves the zero pattern fixed. This is the case of a moved class, and the four labels attain the stronger lower bound $p+1$.

**The minimum is unique up to names. The required comparison need not be minimal.** Pairing has no smaller nonconstant compatible reduction, although another comparison has fewer labels. Continued replacement alone cannot make the experimental decision between them.

## 235.5. Each further level contributes one prime

Keep $n=p^k$. A change passes the first test when it is the difference between a hidden change and its rotation. Require the hidden change itself to pass that test, and continue to depth $r$. The single final answer is

$$
T_r(x)=1\quad\Longleftrightarrow\quad x\in\Delta^r L,
\qquad \Delta^0 L=L .
\qquad (235.4)
$$

**Theorem 235.5.** With all hidden endings available, the depth-$r$ test has precisely $p^r$ continuation rows. Every row at one depth splits into $p$ rows at the next.

**Proof.** Two beginnings give the same row exactly when their difference lies in $\Delta^rL$. Addition proves one direction. For the other use an ending that cancels one beginning.

The map $\Delta$ is injective on $L$. Its kernel consists of constant vectors whose total is zero. Applying $\Delta^j$ therefore gives a bijection

$$
L/\Delta L\ \longrightarrow\ \Delta^j L/\Delta^{j+1} L .
$$

Theorem 235.3 gives $p$ possibilities for each further class within its parent. Multiplication of the successive indices gives $p^r$. $\square$

![On a three-place cycle, zero, one, two and three successive difference requirements have 1, 3, 9 and 27 continuation classes.](figures/addenda-233-235/splits.png)

At $n=3$, $I+S+S^2=0$ on total-zero changes. Thus $\Delta^2=-3S$. The second test asks whether every change is divisible by three. Two independent residues give nine records. At $n=2$, $\Delta$ doubles each hidden change. At mixed lengths §235.3 gives $L=\Delta L$, so the entire sequence stays at one class.

## 235.6. A construction of every required record

The index calculation gives the number of records. A direct construction also gives a way to read each one. Put $m=p^{k-1}$. It suffices to keep the $m$ remainder totals because every proper divisor divides $m$.

For $x\in L$ use the integer potential $U_i=-\sum_{j<i}x_j$ of §235.2. Its block sum $B=\sum_{j=0}^{p-1}U_{i+jm}$ is independent of $i$ since its successive differences are the retained sums of $x$. Adding over $i=0,\ldots,m-1$ gives

$$
mB=\sum_{i=0}^{n-1} i\,x_i .
$$

Read the first digit $d$ as the residue of $B$ modulo $p$ in $0,\ldots,p-1$. Let $c$ be the periodic indicator of the last $m$ places in each cycle. Every block at spacing $m$ contains one such place. Write

$$
q=(B-d)/p,\qquad y=U-dc-q,\qquad
x=d\Delta c+\Delta y .
\qquad (235.5)
$$

The constant $q$ is subtracted at every position. Every block sum of $y$ equals $B-d-pq=0$, so $y$ is hidden. The digit is forced since two potentials for $x$ differ by a constant, changing $B$ by a multiple of $p$. With the digit fixed, injectivity of $\Delta$ on $L$ forces $y$.

Repeating on $y$ gives a unique word of $r$ digits and a unique hidden remainder $w$,

$$
x=\sum_{j=0}^{r-1}d_j\Delta^{j+1}c+\Delta^r w .
$$

Each word occurs by setting $w=0$. Two words first differing at place $j$ give different classes at depth $j+1$. This gives a complete encoding in $p^r$ states. For example, at $n=3$ the change $(1,0,-1)$ gives $U=(0,-1,-1)$, $B=-2$ and first digit 1. Here $c=(0,0,1)$ and $q=-1$, so the remainder is $(1,0,-1)$ again. Its first two digits are $1,1$.

The digits label possibilities. Adding two changes need not add their digits separately without carries.

### Before a realization is chosen

By Theorem 234.3 any realization answering every designated ending requires at least $p^r$ states. With fewer states there must be two beginnings given the same state and one ending requiring opposite answers. This is the direct connection to Mathematics Before Occupancy.

## 235.7. What the prime orbit counts

Take $a$ distinct starting answers. For each starting answer allow an independent choice of a hidden class at relative period $n$. Independence here means that every combination is admitted. The number of joint choices is $h(n)^a$. Its logarithm is

$$
\ln\!\big(h(n)^a\big)=a\ln h(n)=a\Lambda(n),
\qquad (235.6)
$$

where $\Lambda(n)$ is $\ln p$ on powers of a prime $p$ and zero otherwise. We take the logarithm of the number of classes. A position sum itself is a residue.

### The contact in Evaluation 006

[Evaluation 006, Theorem 006.2](https://github.com/r2dscience/r2d-independent-research/blob/main/evaluations/006-openai.md#L104-L145) considers two translated copies of a nonnegative smooth window $w$ with $V=\int e^t w(t)^2\,dt>0$. Place them at $\ln a$ and $\ln b$, $b=an$. Take the width small enough to isolate the integer ratio $n$ and separate the two windows.

Under the displacement and normalization identities cited in that evaluation, the finite contribution after subtracting the archimedean part and dividing by $V$ is

$$
C(a,an)=
\begin{cases}
a\ln p,&n=p^k,\ k\ge1,\\
0,&n\text{ has at least two distinct prime factors}.
\end{cases}
$$

Indeed a finite displacement $j\ln p$ contributes only if $p^j=n$. Then the windows coincide after translation and the integral contributes $aV$ with weight $\ln p$. This is exactly (235.6).

At $a=4$, ratios $2,4,8$ all give sixteen joint possibilities and weight $4\ln2$. Ratio six gives one and weight zero. A relative period of eight, an elementary multiplicity of two and three successive binary decisions are distinct quantities.

For a single common change of origin across the $a$ classes, the comparisons can be coupled. The factor $a$ in (235.6) specifically counts independent choices, one per starting answer. This assumption is as consequential as the change of counting unit in §233.7.

In particular the exponent $k$ in the arithmetic period and the depth $r$ in (235.4) serve different purposes. The period locates the recurrence. A further completion test determines how much of the change must survive. Nothing in this identification turns the logarithmic displacement into elapsed physical time.

## 235.8. An independent numerical reading

We repeated the window comparison at $a=4$ for the eleven integer ratios $n=2,\ldots,12$. A width of $0.078<\ln(13/12)$ isolates each integer. We used $w(t)=\exp[-4s^2/(1-s^2)]$ for $|s|<1$, with $s=2t/0.078$, and zero elsewhere.

The spectral calculation takes the ordinates and the two window positions as inputs. The arithmetic calculation uses exact integer count matrices. Teal bars give the logarithms of the resulting indices. Red dots give the values from 320 positive zeta ordinates. The two results are compared only at the end.

![The computed spectral readings for ratios two through twelve are compared with the logarithms of the finite indices.](figures/addenda-233-235/check.png)

The maximum absolute discrepancies over the eleven ratios were $6.1734\times10^{-3}$ with 80 positive ordinates, $2.5855\times10^{-4}$ with 160 and $2.3572\times10^{-6}$ with 320. These are observed discrepancies in finite sums. They provide no certified bound on the omitted terms. The source package also reproduces the original five comparisons of Evaluation 006 separately.

### What is established

The Lean proofs identify the displacement classes with the extensions, give the unique minimum for nonconstant compatible classifications on a prime power and construct the $p^r$ records. They also show that an undersized realization necessarily fails on some common ending. The logarithmic comparison uses the analytic inputs of Evaluation 006. The spectral calculation is an numerical check of the finite weight.

Consider a physical account offering eight states for the three-place comparison at depth two. We can rule it out before knowing what occupies any state. Nine distinct beginnings each have an ending that distinguishes them from the others. Eight states must merge at least two. Experiment must establish whether nature requires those endings. Once it does, the ninth distinction is compulsory.
