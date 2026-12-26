---
r2d_id: "addendum-213"
title: "R²D Addendum 213 — The Form of Muscle"
subtitle: "Did the form change when the count stayed at two?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 213
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-26"
promotion_basis: "explicit_author_authorization_2026-12-26"
date: "2026-12-26"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 26, 2026  
**Status:** Author-approved for canon publication

**Two myosin heads were attached. I detached one of them and attached another. Two heads were still attached. I asked how many ways the muscle could give me its new reading. I got three answers. One, four and six.**

## 213.1. Which form did I change?

Give me four places at which a head can be attached or detached. For this comparison admit all sixteen assignments. Mark an attachment by $1$. Read the first two places together and the last two together. Start at $1100$. Detach the second head and attach the third. I now have $1010$.

| What I require to be the same | Before | After | Ways to give the last reading |
|:---|:---:|:---:|---:|
| Identity of the attached places | $1100$ | $1010$ | 1 |
| Number attached in each pair | $(2,0)$ | $(1,1)$ | 4 |
| Number attached in all four | $2$ | $2$ | 6 |

Which answer describes the muscle? I can give all three answers for the very same preparation. I can even make all three counts from one record.

If I require one attachment in each pair, I have two choices in the first pair and two in the second. Each choice in the first can accompany either choice in the second. If I ask only for two attachments, I must also admit both attachments in the first pair or both in the second. I get

$$
1+2\cdot 2+1=6.
\qquad (213.1)
$$

What permitted me to multiply in the middle of this expression? What permitted me to add at the two ends?

The four places and their pairing are a counting example. I have yet to identify the places that can replace one another in a muscle.

**Before I can describe a change in the form of muscle, I have to say what I counted as one muscle and which changes that One can sustain.**

## 213.2. How many anatomical forms have I seen?

A muscle is wet and yields to my touch. In a muscle fiber I can see striations. At another scale I can resolve a thick filament and distinguish individual myosin molecules. In our spectroscopic comparison we distinguished two orientations of the myosin light-chain domain and measured their populations [3].

Which of these is the anatomical form of muscle?

I face the same question at the scales of an atom, a peptide, a folded protein, a protein assembly and a sarcomere. At each scale I have a different One and a different count of subordinate ones. The folded protein whose form I wish to explain in one comparison can replace another protein as one member of an assembly in the next. Whether that replacement preserves the assembly depends on what the assembly requires of the protein.

Consider a head that can remain the same head through a change of orientation. In the comparison that resolves orientations I have lost one member of one class and gained a member of another. In a comparison of the spacing of successive striations I may have recorded no change at all.

Registering both scales in one experiment would give me an additional relationship. I could ask **which head made the transition at which place in the striation**. Neither separate list supplies that correspondence.

## 213.3. What survives when I replace the ones with One?

Let $E$ be a finite domain admitted by the enclosing comparison. A reading $f:E\to A$ specifies which assignments can replace one another. Write $W_f(a)=|f^{-1}(a)|$. A receiving reading $g:A\to B$ can require less of each assignment. Take the label sets to be finite.

**Theorem 213.1 (The carried multiplicity).** The two successive replacements give

$$
W_{g\circ f}(b)=\sum_{a:\,g(a)=b} W_f(a).
\qquad (213.2)
$$

**Proof.** Each assignment giving $b$ gives exactly one of the indicated intermediate labels. Their fibers are disjoint and exhaust the receiving fiber. $\square$

In the last row of the opening table I replace three pair readings with One. Had I carried just the number of readings, I would have obtained three where I needed six. The receiving relationship specifies the count I must carry.

As in [Addendum 177, §§9–10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-177-what-did-boltzmann-count.md), multiplicity includes the relationship under which the many are One. A list of numbers can lose that relationship.

## 213.4. Can I change the form and keep every multiplicity?

Return to $1010$. Keep two pairs, but now put the first place with the third and the second with the fourth. Each of the nine possible pair readings still has exactly its former multiplicity. Exchanging the two middle places gives a bijection between corresponding fibers.

Compare $1010$ with $1001$. The original pairing gives $(1,1)$ twice. The new pairing gives $(2,0)$ and $(1,1)$. I preserved the size of every class and changed which assignments could replace one another.

What if the next reading is required to be a function of the preceding one? Give me two independently admitted assignments $x,y$. Count all ordered pairs, including repetitions. Write

$$
G_f=\{(x,y)\in E^2:f(x)=f(y)\},\qquad
|G_f|=\sum_a W_f(a)^2.
\qquad (213.3)
$$

**Theorem 213.2 (When the agreement count is decisive).** For a successive replacement, $G_f\subseteq G_{g\circ f}$. Their counts agree exactly when $g$ separates all distinct labels attained by $f$.

**Proof.** Applying $g$ preserves every equality of labels. If $g$ identifies two different attained labels, choose an assignment giving each. This ordered pair is added to the agreement set. Conversely, any added pair supplies two such labels. Finite inclusion with equal counts is equality. $\square$

With the original pairing, one pair has multiplicities $1,2,1$. For the two pairs together, the number of agreements is $(1^2+2^2+1^2)^2=36$. Keeping only the total gives $1,4,6,4,1$ and

$$
1^2+4^2+6^2+4^2+1^2=70.
\qquad (213.4)
$$

I gained thirty-four agreements. Yet changing the pairing gave me thirty-six agreements again. There is no contradiction. The new pair reading cannot be obtained from the old pair reading.

**I can test loss by counting agreements once I know that one reading replaces the other. Equal counts alone cannot establish that relationship.** This is the distinction between the two comparisons in [Addendum 211, §10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-211-retained-closure-and-the-readability-of-consciousness.md).

## 213.5. What did Carnot require of a working body?

Carnot described the action of heat through the “changes of volume or of form which it produces in bodies” [1]. On the preceding page he considered a metal bar that lengthens and shortens. Attach a load to the bar. The change in length is a change in the form of one bar. What determines how far the bar can move the load?

I can ask the same question of a shortening muscle. What must the muscle be able to change, sustain and repeat to lift a weight?

Boltzmann counted the arrangements compatible with each distribution [2]. In my reading of Carnot, this supplies a way of describing the form of a working body. In muscle I can identify the two sides of the comparison experimentally. I can resolve a molecular switch. I can also measure the force the ensemble sustains while its members switch [3–5].

The striation and the distribution of attachments each describe a form of muscle. To describe the first I must retain spatial correspondence. To count the second I can release the identity of the attached head. A molecular photograph of one assignment leaves open which other assignments the muscle admits.

## 213.6. Did I already have the whole curve?

Let the native comparison admit every subset of $N$ distinguishable places and retain the number $k$ attached. Then

$$
W_N(k)=\binom Nk,\qquad \sum_{k=0}^N W_N(k)=2^N.
\qquad (213.5)
$$

**Theorem 213.3 (Recovery from neighboring readings).** For $0\leq k<N$,

$$
(k+1)W_N(k+1)=(N-k)W_N(k).
\qquad (213.6)
$$

Any count profile satisfying these comparisons equals its initial value times $\binom Nk$ at every $k$.

**Proof.** Mark a place to be added to a $k$-element subset. Equivalently, mark a place to be removed from the resulting $(k+1)$-element subset. These are the two counts in (213.6). Starting at zero, each positive multiplier $k+1$ determines the next value uniquely. The empty subset fixes $W_N(0)=1$. $\square$

I had already used the logarithm of this comparison in the binary mechanical system [6]. What had I measured when I compared adjacent heights?

## 213.7. What did the force measurement retain?

In the ideal equilibrated binding comparison of [Addendum 165, §4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md), $d/N$ is the displacement per switch in the selected mechanical calibration, $B^\circ$ is the favorable binding energy at the specified chemical activities, and

$$
\frac{F_{\mathrm{iso}}(k)d}{N}
=B^\circ+k_BT\ln\frac{W_N(k+1)}{W_N(k)}
=B^\circ+k_BT\ln\frac{N-k}{k+1}.
\qquad (213.7)
$$

The logarithmic ratio is the change of dimensionless entropy. The mechanical and chemical terms give it physical units. If I knew every such difference at the same calibration, I could recover every relative height by adding the differences and exponentiating. A common multiplier of all the heights would cancel.

At four places the successive ratios are $4,3/2,2/3,1/4$. Start at one and multiply in turn. I recover $1,4,6,4,1$. I can recover the curve from these ratios because the enclosing comparison has already specified which changes count as neighbors.

In the isometric experiments of 1999 we changed inorganic phosphate and measured force and myosin populations together [4]. Force changed appreciably with little change in the resolved fractions. At fixed $N$ and $d$, the chemical term in (213.7) can change the force at a given occupancy. Those measurements did not determine every adjacent ratio or the width of the occupancy distribution.

## 213.8. What does ATP change?

Hold the permitted assignments and their occupancy classification fixed. Changing load can change the binding balance. ATP-supported detachment renews the detached class. A return through binding can occur again. At steady occupancy the number entering a class can equal the number leaving it while chemical turnover continues [5, 6].

The number $2^N$ need never change during this operation. The counts compatible with different occupancies differ, and the muscle can change which occupancy it realizes. If the intervention also changes which places can participate together, I must specify the new multiplicity.

The distinction matters at stall. I can maintain force at zero shortening velocity and continue to turn over ATP. The heat associated with shortening then vanishes in Hill’s comparison. The muscle can still produce heat.

**What part of the form of muscle is readable when it shortens?**

## 213.9. How much of the bell did I count?

Give the occupancy classes nonnegative reference weights $p_0,\ldots,p_N$ with sum one. Admit every ordered pair with product weight. These are two copies of the reference comparison. Two successive observations of an active muscle need not have this relationship.

Ask by how much the second occupancy exceeds the first. Extend $p$ by zero outside its range. Put

$$
D(r)=\sum_k p_kp_{k+r},\qquad C=D(0)=\sum_kp_k^2.
\qquad (213.8)
$$

**Theorem 213.4 (Area relative to agreement).** The difference profile is symmetric, attains its maximum at zero and satisfies

$$
\sum_{r=-N}^N D(r)=1,\qquad
\boxed{\sum_{r=-N}^N\frac{D(r)}{D(0)}=\frac{1}{C}=M_{\mathrm{eff}}.}
\qquad (213.9)
$$

**Proof.** Exchanging the two copies reverses $r$. Each pair occurs in exactly one bin, so the total is the product of the two unit sums. The inequality $2p_kp_{k+r}\leq p_k^2+p_{k+r}^2$ gives $D(r)\leq C$ after summation. At least one weight is positive. Divide by $C$. $\square$

Take just the central contribution to agreement at four unbiased places. Of the sixteen assignments, six give two attachments. All six can be paired with all six. Their contribution is $36/256$. Demanding identical attached places in those two readings would have retained only $6/256$.

A probability profile always sums to one. Here I set the **height at agreement** to one. The sum now measures the number of unit-height bins giving the same area. For four unbiased places the height at agreement is $70/256$. The sum is $128/35$.

**Corollary 213.1 (Joining two classes).** Combining weights $a,b$ in one class adds $2ab$ to agreement. If both are positive, the relative area decreases.

**Proof.** The new square is $(a+b)^2$ in place of $a^2+b^2$. Total weight remains one. $\square$

The order of these operations matters. First define which assignments agree. Then count the area relative to their agreement. In §213.4 I would have obtained $256/36$ had I retained both pair readings.

## 213.10. How could a heat measurement read an area?

Let $F_0$ be isometric force in the Hill comparison, $V_0$ unloaded shortening velocity, $r_0$ the matched native recurrence rate and $d$ its displacement reference. Write $a_H$ for Hill’s shortening-heat coefficient [7]. The term $a_HV$ is a heat rate. At zero external load the relation in [Addendum 165, §§8–9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md) gives

$$
F_0 d r_0=a_H V_0,\qquad
\frac{a_H}{F_0}=\frac{dr_0}{V_0}.
\qquad (213.10)
$$

What must a recurrence retain for this ratio to read (213.9)? [Addendum 161, §3](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-161-thermal-fluctuations-before-physical-scaling.md) proposed that the interval assigned to class $k$ be $d_k=dp_k$, that its recurrence weight also be $p_k$, and that $V_0=Nr_0d_{\mathrm{eff}}$. Take $N,F_0,d,r_0$ positive.

**Theorem 213.5 (The mechanical comparison).** Under these assignments,

$$
d_{\mathrm{eff}}=\sum_kp_kd_k=dC,\qquad
\frac{a_H}{F_0}=\alpha_N(p):=\frac{1}{NC}.
\qquad (213.11)
$$

Consequently,

$$
\boxed{N\frac{a_H}{F_0}=\sum_{r=-N}^N\frac{D(r)}{D(0)}.}
\qquad (213.12)
$$

**Proof.** Substitution in the interval average supplies the second factor of $p_k$. Substitute the resulting velocity in (213.10), cancel the common positive factors and apply (213.9). $\square$

Consider a second assignment. Give every class the uniform interval $d/N$. The same weights give $d_{\mathrm{eff}}=d/N$ and now (213.10) gives $a_H/F_0=1$. With four unbiased places (213.11) gives $32/35$.

The spacing between adjacent fractional occupancies is always $1/N$. It does not settle which mechanical interval a whole class contributes to shortening. **The interval assignment is a physical question.** In what follows I calculate the count statistic $\alpha_N$. Its identification with the normalized shortening-heat coefficient is the prediction.

There are $N+1$ occupancy classes. The effective number of classes can exceed $N$. At $N=1$ and balance, (213.11) gives two. A physical model requiring a scaling factor no greater than one excludes this case. Counting alone has no such restriction.

## 213.11. Where is π in muscle?

Give each of the $2^N$ assignments equal weight. Thus $p_k=2^{-N}\binom Nk$. I mark the attached places in the second copy and the detached places in the first. If the first copy has $i$ attached and the second has $j$, the combined count is $N+j-i$.

**Theorem 213.6 (The doubled comparison).** At every signed difference $-N\leq r\leq N$,

$$
D(r)=\frac{\binom{2N}{N+r}}{4^N},\qquad
c_N:=D(0)=\frac{\binom{2N}{N}}{4^N}.
\qquad (213.13)
$$

**Proof.** Complementing the first copy is reversible. Choosing any $N+r$ of the $2N$ places therefore specifies exactly one of the original ordered pairs with difference $r$. All $4^N$ pairs have equal weight. $\square$

The five heights in the opening comparison belonged to four places. Their difference curve has nine heights. Before division by $256$ these are

$$
1,\ 8,\ 28,\ 56,\ 70,\ 56,\ 28,\ 8,\ 1.
\qquad (213.14)
$$

Keep the imbalance spacing $1/\sqrt N$ of [Addendum 198, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-198-pi-before-radius.md). It carries no unit of physical length. For a general profile define $I_N$ by this spacing times (213.9). At balance I obtain

$$
I_N=\frac{1}{\sqrt N}\sum_r\frac{D(r)}{D(0)}
=\sqrt N\,\alpha_N=\frac{4^N}{\sqrt N\binom{2N}{N}}.
\qquad (213.15)
$$

This is the very same finite area as in Addendum 198 with $m=N$. The factor of two in the number of places came from asking two copies to agree. No second set of motors has been introduced into the muscle.

One area tends to $\sqrt\pi$. Its square tends to $\pi$. The sum runs over differences in occupancy at fixed $N$. **I do not sum over muscles of increasing size.**

## 213.12. How much of π is present at finite count?

**Theorem 213.7 (The balanced interval).** Write $U_N=N\alpha_N^2$ at balance, and $L_N=(1-1/(4N))U_N$ for $N\geq1$. Then

$$
L_N<\pi<U_N=\frac{16^N}{N\binom{2N}{N}^2},\qquad
\lim_{N\to\infty}U_N=\pi .
\qquad (213.16)
$$

**Proof.** By (213.15), $U_N=I_N^2$. Cancel successive central coefficients as in [Addendum 206, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-206-pi-before-geometry.md). This gives

$$
U_{N+1}=U_N\left(1-\frac{1}{(2N+1)^2}\right),\qquad
L_{N+1}-L_N=\frac{U_N}{4N(2N+1)^2}.
\qquad (213.17)
$$

The upper endpoint decreases from four and the lower increases from three. The gap $U_N/(4N)$ tends to zero. Expanding the factorials gives $U_N=(2+1/N)\prod_{j=1}^N (2j)^2/((2j-1)(2j+1))$. The Wallis product tends to $\pi/2$ [8]. Strict nesting gives the strict bounds. $\square$

At four places $U_4=4096/1225$ and $L_4=768/245$. The interval concerns an exact count. Experimental error in a heat measurement would require a separate interval.

## 213.13. Could I recover the form from the entire paired curve?

Consider these two positive profiles on three classes.

| Profile | $12p_0$ | $12p_1$ | $12p_2$ | Mean occupancy |
|:---|---:|---:|---:|---:|
| A | 1 | 5 | 6 | $17/12$ |
| B | 3 | 7 | 2 | $11/12$ |

Each gives $144D(r)=6,35,62,35,6$ in order from $-2$ to $2$. For example, the zero bins are $1+25+36=9+49+4=62$. Even reversal of the labels cannot turn A into B.

These profiles arise even with independent switches. Give the first switch weight $2/3$ for attachment. Give the second weight $3/4$ in A and $1/4$ in B. Multiplying the two binary factors gives the two rows.

Agreement fails to recover the individual weights. Here even **all** the differences fail. What could I recover if the enclosing relationship supplied more than a list of weights?

## 213.14. Can one number recover what the whole curve lost?

Require each place to have the same binary reference and admit the full product. Write

$$
p_k(q)=\binom Nk q^k(1-q)^{N-k},\quad
t=4q(1-q),\quad 0\leq q\leq1 .
\qquad (213.18)
$$

Let $C_N(q)=\sum_k p_k(q)^2$ and write $\alpha_N(q)=1/[NC_N(q)]$. I use $q$ for the reference fraction. The realized fraction $k/N$ can differ from $q$.

**Theorem 213.8 (A biased pair counted by balanced pairs).** With $c_0=1$ and $c_j$ as in (213.13),

$$
C_N(q)=\sum_{j=0}^N \binom Nj t^j(1-t)^{N-j}c_j .
\qquad (213.19)
$$

**Proof.** Complement the first reading as before. For a single place the polynomial that counts the combined number of marks is

$$
(1-q+qz)(q+(1-q)z)=(1-t)z+\frac t4(1+z)^2 .
\qquad (213.20)
$$

Raise to the $N$th power and read the coefficient of $z^N$. On the left the occupancies must agree. On the right, choose $j$ places to supply the quadratic term. The other places supply $N-j$ marks. The remaining $j$ marks have weight $\binom{2j}{j}/4^j$ within their branch. $\square$

**Theorem 213.9 (Recovery up to exchange).** At any fixed $N>0$ and $q,u\in[0,1]$,

$$
\alpha_N(q)=\alpha_N(u)
\quad\Longleftrightarrow\quad q=u\ \text{or}\ q=1-u .
\qquad (213.21)
$$

**Proof.** Since $c_{j+1}/c_j=(2j+1)/(2j+2)$, the sequence decreases strictly. Increase the weight of choosing the quadratic term at just one place. For every count $j$ at the remaining places, a positive amount of conditional weight passes from $c_j$ to $c_{j+1}$. Increasing the weight at all places in succession strictly decreases (213.19). Thus agreement determines $t$. Factoring $q(1-q)-u(1-u)$ gives the two alternatives. $\square$

The missing information in this family is just which side of half occupancy I am on. It was the assumption of a common binary reference that made one number so informative.

## 213.15. Must I approximate the bell by a Gaussian?

I can do the comparison at finite count. Use brackets for the average with the weights in (213.19), and put $m=Nt>0$. Then

$$
\langle j\rangle=m,\qquad
\left\langle\frac{1}{j+1}\right\rangle
=\frac{1-(1-t)^{N+1}}{(N+1)t}\leq\frac1m.
\qquad (213.22)
$$

The first identity marks one selected place. For the second use $\binom Nj/(j+1)=\binom{N+1}{j+1}/(N+1)$ and remove the empty choice on $N+1$ places.

**Theorem 213.10 (Finite bounds for a biased pair).** For $N>0$ and $0<q<1$,

$$
\frac{1}{\sqrt{\pi(m+1)}}\leq C_N(q)
\leq\frac{1}{\sqrt{\pi m}}+\frac{1}{2m}.
\qquad (213.23)
$$

**Proof.** For $j\geq0$ the balanced bounds give

$$
1\leq\pi(j+1)c_j^2,\qquad
\pi(j+1)c_{j+1}^2\leq1 .
\qquad (213.24)
$$

Indeed, for $j\geq1$ use (213.16) and $(1-1/(4j))(j+1)\geq j$ for the first inequality. At zero use $c_0=1$. The second follows from the upper endpoint at $j+1$.

Set $x=\sqrt{\pi(m+1)}c_j$ and $y=(j+1)/(m+1)$. Then $yx^2\geq1$ and $2x+y\geq2x+1/x^2\geq3$, since $(x-1)^2(2x+1)\geq0$. Average and use $\langle y\rangle=1$ to obtain the lower bound.

For the upper bound put $v=\sqrt{\pi m}\,c_{j+1}$. Then $2v\leq1+v^2\leq1+m/(j+1)$. Also

$$
c_j=c_{j+1}+\frac{c_j}{2(j+1)},\qquad 0<c_j\leq1 .
\qquad (213.25)
$$

Average the inequality for $v$ to get $2\langle v\rangle\leq1+m\langle 1/(j+1)\rangle\leq2$. In (213.25) the first contribution therefore averages at most $1/\sqrt{\pi m}$ and the second averages at most $1/(2m)$. Apply (213.19). $\square$

## 213.16. Where is the semicircle?

**Theorem 213.11 (The two normalizations).** For each fixed $0<q<1$,

$$
\lim_{N\to\infty}\sqrt N\,\alpha_N(q)=\sqrt{\pi t},\qquad
\lim_{N\to\infty}N\alpha_N(q)^2=4\pi q(1-q).
\qquad (213.26)
$$

Compare each bias with balance at the same $N$. Neither coordinate below requires a value of $\pi$.

$$
X=2q-1,\qquad Y_N=\frac{\alpha_N(q)}{\alpha_N(1/2)},\qquad
\boxed{\lim_{N\to\infty}(X^2+Y_N^2)=1.}
\qquad (213.27)
$$

**Proof.** Multiply (213.23) by $\sqrt N$. The lower bound becomes $1/\sqrt{\pi(t+1/N)}$ and the upper becomes $1/\sqrt{\pi t}+1/(2t\sqrt N)$. Both tend to $1/\sqrt{\pi t}$. Invert and square to obtain (213.26). Division by the balanced limit gives $Y_N\to\sqrt t$. Now $(2q-1)^2+t=1$. $\square$

At either endpoint every pair agrees. Then $\alpha_N=1/N$ and $Y_N=c_N$, positive at finite $N$ and tending to zero. Near an endpoint use the finite expression. The proof at fixed interior $q$ supplies no uniform relative error for a bias changing with $N$.

For $q=1/4$, the abscissa is $-1/2$ and the ordinate tends to $\sqrt3/2$. At $q=3/4$ I recover the same ordinate on the other side of the arc.

This semicircle compares a family of references. One point describes each comparison. The ordinate is a ratio of coefficients. An individual head need never move in a circle.

## 213.17. What could I test in muscle?

Suppose I have identified $N$ independently of the shortening measurement. What do I expect to see? Here are calculations from the finite sums. The last two columns use $q=1/4$.

| $N$ | $\alpha_N(1/2)$ | $N\alpha_N(1/2)^2$ | $Y_N$ | $X^2+Y_N^2$ |
|---:|---:|---:|---:|---:|
| 4 | 0.914286 | 3.343673 | 0.841868 | 0.958742 |
| 10 | 0.567546 | 3.221089 | 0.858128 | 0.986384 |
| 30 | 0.324955 | 3.167881 | 0.863553 | 0.995724 |
| 100 | 0.177467 | 3.149456 | 0.865298 | 0.998740 |
| 500 | 0.079286 | 3.143164 | 0.865881 | 0.999750 |

These are calculated counts. The four-place example supplies no estimate of the size of a muscle ensemble.

**Corollary 213.2 (The balanced muscle prediction).** For a family satisfying the mechanical comparison of Theorem 213.5 at balance for all sufficiently large native counts, substitution into Theorem 213.7 gives

$$
\boxed{\lim_{N\to\infty}N\left(\frac{a_H(N)}{F_0(N)}\right)^2=\pi.}
\qquad (213.28)
$$

**First measure the classes.** Resolve the participating comparison, its occupancy weights and the interval contributed by each class. Test the recurrence weights against the same reference. An occupancy histogram collected at stall requires a demonstrated correspondence to the unloaded comparison. Increasing the number of equivalent comparisons in parallel can increase total force without changing $N$ in any one of them.

**Then measure the heat.** Resolve the shortening contribution separately from maintenance heat. Compare $a_H/F_0$ with $1/(N\sum_k p_k^2)$ using the independently measured weights. A failure here bears on the mechanical identification even if the profile looks Gaussian. The exact comparison is available for an asymmetric or nonbinomial profile as well.

**Finally change the bias.** Where the common binary reference holds, compare separate matched determinations at $q$, $1-q$ and $1/2$. The first two predictions agree exactly at every $N$. The ratio to the third tests the shape. The absolute balanced coefficient tests the scale. A common factor in all coefficients would disappear from the semicircle and remain in the test of (213.16).

Two samples can have the same mean and different sums of squares. The mechanical comparison (213.11) could survive a failure of the binary model (213.18).

Fitting $N$ to Hill’s coefficient and then using the fitted count to recover $\pi$ would return the assumption I had put into the fit.

## 213.18. What stayed the same?

Return to the two attached heads. In going from $1100$ to $1010$ I changed which heads were attached. I changed the count in each pair. I preserved the total. I also preserved the entire list of possibilities under each of those comparisons.

Now leave the heads alone. Change which places are paired. I can keep every number in the multiplicity table and change the answer to the question of which attachments can replace one another. If I only change the grouping in my notebook I have made a new reading. To change the muscle in this second sense I must change which places the muscle itself requires to act together.

I began by asking whether the form of muscle was the form I could see. I can see a striation only in a comparison that preserves a correspondence among many molecular assemblies. I can resolve a change in a motor protein only in a comparison that keeps distinctions the striation can lose. Each is a form. Each is a multiplicity. Each can be One in one comparison and one in another.

In the binding comparison I read the relationship between neighboring heights of a multiplicity landscape. In the shortening comparison I propose to read the area of the paired difference profile relative to its height at agreement. The count that gives this area its limiting coefficient is the one I made in [Addendum 207, §5](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md) before giving any place a length.

This is *area before radius* in the working body with which I began.

**What I call the form of muscle depends on which changes the enclosing One can sustain while remaining that One.**

### Sources

1. S. Carnot, [*Reflections on the Motive Power of Heat*](https://www.gutenberg.org/cache/epub/78610/pg78610-images.html) (1824), English translation, pp. 48–49.
2. L. Boltzmann, [On the relationship between the second fundamental theorem and probability calculations](https://doi.org/10.3390/e17041971) (1877), translated by K. Sharp and F. Matschinsky, *Entropy* **17** (2015), §I.
3. J. E. Baker et al., [Myosin light-chain-domain rotation](https://doi.org/10.1073/pnas.95.6.2944), *PNAS* **95** (1998), 2944–2949.
4. J. E. Baker et al., [Mechanochemical coupling in spin-labeled, active, isometric muscle](https://doi.org/10.1016/S0006-3495(99)77100-6), *Biophysical Journal* **77** (1999), 2657–2664.
5. J. E. Baker and D. D. Thomas, [A thermodynamic muscle model and a chemical basis for A. V. Hill’s muscle equation](https://doi.org/10.1023/A:1005615925390), *Journal of Muscle Research and Cell Motility* **21** (2000), 335–344.
6. J. E. Baker, [Thermodynamics and kinetics of a binary mechanical system](https://doi.org/10.1021/acs.langmuir.2c01622), *Langmuir* **38** (2022), 15905–15916.
7. A. V. Hill, [The heat of shortening and the dynamic constants of muscle](https://doi.org/10.1098/rspb.1938.0050), *Proceedings of the Royal Society B* **126** (1938), 136–195.
8. [Wallis product in Mathlib](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Real/Pi/Wallis.lean), theorem *Real.Wallis.tendsto_W_nhds_pi_div_two*.

### Formal verification

Lean checks the replacement counts, recovery from adjacent ratios, all difference bins, the conditional Hill identity and its uniform-interval control, the finite bounds on $\pi$, the biased mixture, recovery up to exchange and the semicircle limit. The physical choice of classes, their mechanical intervals and the correspondence between recurrence and measured heat require independent observations.
