---
r2d_id: "addendum-259"
title: "R²D Addendum 259 — From Boltzmann to the Absolute Shtuka"
subtitle: "R²D and the foundational role of enclosing multiplicity"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 259
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-30"
promotion_basis: "explicit_author_authorization_2026-12-30"
date: "2026-12-30"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 30, 2026

**Status** Author-approved for canon publication

## Abstract

Flip the second of two switches at every tick. A detector reading the first switch reports persistence. A detector reading the second reports change. Both watch the same motion. Each distinguishes two classes of two microstates. What determines which detector sees a cycle?

R²D begins with **which realizations count together as One**. One enclosing multiplicity admits two readings. We realize the same replacement rule with switches and with Frobenius acting on pairs of square roots. Geometry, information, computation and frequency follow from four questions we can ask of the same classification. A third reading exposes the limit of observation. Two different classifications can give the same complete signal, even though the finite reference used in the proposed absolute shtuka distinguishes them.

## 259.1 Which two count as One?

An enclosure specifies a domain $\Omega$ of compatible realizations and a classification $\pi:\Omega\to I$. For a class $i$, write

$$
C_i=\{x\in\Omega:\pi(x)=i\},\qquad W_i=|C_i|.
$$

Boltzmann’s expression $S_i=k_{\mathrm B}\ln W_i$ requires the decision that defines $C_i$. Knowing $W_i=2$ leaves that decision open. Is the other realization that counts with $A$ the one we call $B$, $C$ or $D$?

Let two binary readings $r,c$ admit every joint answer and together distinguish any two realizations. Name the addresses

$$
A=(+,+),\quad B=(+,-),\quad C=(-,+),\quad D=(-,-).
$$

**Proposition 259.1.** There is exactly one replacement $g$ that preserves the first reading and moves every realization.

**Proof.** Each joint answer occurs exactly once. In each row there are therefore exactly two positions. Moving within a row therefore means going to its only other position. Hence

$$
g=(A\,B)(C\,D),\qquad (r,c)\longmapsto(r,-c).
$$

This map satisfies both requirements. $\square$

The choice of what must persist enters explicitly. Preserving the second reading would select a different replacement. This is why the figure begins with two groupings and one specified rule of change.

<!-- page -->

![Figure 259.1. Read from the top down. Each side uses the same four addresses and the same update. The two lower panels ask how much of the original classification survives.](figures/Addendum259/R2D-Physics-and-Arithmetic.png)

<!-- page -->

## 259.2 Geometry begins with an intersection

The top frame draws the same four positions twice. On the left, two positions count together when they agree on the first sign. On the right, they count together when they agree on the second. The resulting partitions are

$$
\mathcal R=\{AB,CD\},\qquad \mathcal C=\{AC,BD\},
$$

where $AB$ denotes the pair $\{A,B\}$. Each row meets each column in exactly one position. This is an incidence geometry. No distance between switches or between roots has entered its construction.

In the physical realization, let $u$ and $v$ be the settings of two distinguishable switches. The condition $u=+$ selects $AB$. The condition $v=+$ selects $AC$. Their intersection selects $A$.

In the arithmetic realization, choose one root of $x^2=2$ and one of $y^2=3$ as references. A sign says whether the selected root is the reference or its negative. Fixing $x$ selects a row. Fixing $y$ selects a column. Specifying both selects one ordered pair. At the prime 7 we will exhibit all four pairs in a single finite field.

**The common geometry is the pattern of intersections.** The quarter of a circle shaded in the arithmetic frame anticipates a further statement proved in §259.7. The proposed chart assigns ranks to cuts that distinguish the two readings even when their individual ranks agree.

## 259.3 What does one bit mean?

Choose the initial position uniformly from the four. Reading one switch or one root sign reduces the compatible set from four positions to two. Reading the other reduces it from two to one. For any particular answer leaving $W$ of $N$ equally likely positions compatible, the information gained is

$$
I=\log_2(N/W),\qquad
\log_2(4/2)=1,\quad \log_2(2/1)=1.
$$

The first answer supplies one bit and leaves one bit unresolved. Since all the answers to a given reading have equal probability, the Shannon entropy of either reading is also one bit. The joint answer supplies two bits.

Boltzmann asks how many realizations remain within the specified physical class. Either single reading gives $S_i=k_{\mathrm B}\ln 2$. Specifying both gives $k_{\mathrm B}\ln 1=0$ for these two degrees of freedom. The information gained compares two counts. The entropy of the class uses the count that remains.

A bit here acquires its meaning from the enclosure. At $A$, a positive report from the first detector leaves $B$ possible. A positive report from the second leaves $C$ possible. The reports carry equal information and permit different identifications.

<!-- page -->

## 259.4 Computation is replacement on classes

When can a machine compute the next reading from the present one, without access to the underlying realization? For a surjective reading $q$, the required rule is a function $\bar g_q$ satisfying

$$
q(gx)=\bar g_q(q(x)).
$$

**Proposition 259.2.** The rule exists uniquely if and only if $q(x)=q(y)$ implies $q(gx)=q(gy)$.

**Proof.** A function gives the same output on equal inputs. Conversely, choose a representative of each class, apply $g$ and read its class. The implication makes the result independent of the representative. Every class occurs, so the rule is unique. Repetition gives $q(g^n x)=\bar g_q^{\,n}(q(x))$ for every $n\ge 0$. $\square$

Consider a detector that reports only whether the switches are at $A$. It answers “no” at both $B$ and $C$. Their successors are $A$ and $D$, so the next answers differ. This detector cannot compute its own next reading.

The first sign detector computes “keep” and the second computes “reverse.” The arithmetic calculation produces exactly those instructions. The squares modulo 7 are $0,1,2,4$. Thus $3^2=2$ in $\mathbb F_7$, and adjoining $\omega$ with $\omega^2=3$ gives the field $\mathbb F_{49}$. Its four ordered root pairs are $(\pm3,\pm\omega)$. In this field

$$
x^7=(x^2)^3x=8x=x,\qquad y^7=(y^2)^3y=27y=-y.
$$

**Theorem 259.3.** Let $E(u,v)=(3u,\omega v)$ for $u,v\in\{+1,-1\}$, let $F(x,y)=(x^7,y^7)$ and let $g(u,v)=(u,-v)$. Then $E$ is a bijection onto the ordered root pairs and

$$
F^n(E(u,v))=E(g^n(u,v))\qquad(n\ge 0).
$$

**Proof.** Each quadratic has the two displayed distinct roots. The seventh-power calculation proves the equality for one step. Induction proves it for every step. $\square$

## 259.5 Frequency is read relative to a replacement

A sign reading $q$ has multiplier $\lambda$ when $q(gx)=\lambda q(x)$. Starting at $A$, the first detector records $+,+,+,\ldots$ and the second $+,-,+,\ldots$. Their multipliers are $+1$ and $-1$. The signal at any starting position $x$ is therefore

$$
r(g^n x)=r(x),\qquad c(g^n x)=(-1)^n c(x).
$$

One signal is steady. The other completes a cycle in two replacements.

With equal physical ticks of duration $\Delta t$, the alternating signal has frequency $1/(2\Delta t)$. In arithmetic the corresponding phase is $\pi$ per Frobenius iteration. A duration requires a clock. Neither a clock nor an assumption of equal physical intervals is needed to compare the two sequences.

<!-- page -->

## 259.6 What the local factor preserves

At an unramified prime, quadratic reciprocity identifies the action on the two square roots with the value of a quadratic Dirichlet character. This is the quadratic case of the $\mathrm{GL}_1$ correspondence over $\mathbb Q$. For $\mathbb Q(\sqrt{2})$ and $\mathbb Q(\sqrt{3})$ the respective discriminants are 8 and 12. The two characters have the following residue tables, with value zero on nonunits.

| Character | Modulus | Residues giving $+1$ | Residues giving $-1$ |
|:--|:--:|:--:|:--:|
| $\chi_8$ | $8$ | $1,7$ | $3,5$ |
| $\chi_{12}$ | $12$ | $1,11$ | $5,7$ |

At 7, the first polynomial has two roots in the base field. The second has none. Both counts arise by asking which of the two choices Frobenius fixes. More generally, write $N_q(n)$ for the number of **classes** fixed after $n$ applications of the induced rule. For $q=r,c$, with signs valued in $\{+1,-1\}$,

$$
N_q(n)-1=\lambda_q^n=q(g^n A).
$$

Indeed, a permutation of two classes fixes both or exchanges them. Its fixed-class count is 2 or 0. Subtracting the contribution of the constant function leaves the multiplier of the sign function. This is the two-class return formula of Addendum 251. After one step no joint position is fixed, yet both rows return. After two steps all four positions return. Which count we see depends on which returns we can distinguish.

**Proposition 259.4.** The two records starting at $A$ are the coefficient sequences of the local factors at 7. With $T$ a formal variable,

$$
\begin{aligned}
\sum_{n\ge0}r(g^n A)T^n
 &=\sum_{n\ge0}\chi_8(7^n)T^n=\frac{1}{1-T},\\
\sum_{n\ge0}c(g^n A)T^n
 &=\sum_{n\ge0}\chi_{12}(7^n)T^n=\frac{1}{1+T}.
\end{aligned}
$$

**Proof.** The tables give $\chi_8(7)=1$ and $\chi_{12}(7)=-1$. Multiplicativity gives $\chi(7^n)=\chi(7)^n$. Multiplication by $1-\lambda T$ leaves constant coefficient 1 and every higher coefficient zero. Conversely these equations force each coefficient from its predecessor. $\square$

Putting $T=7^{-s}$ gives the usual local factors. This is a precise sense in which arithmetic preserves a frequency in the figure. The factor records every return count of the corresponding two-class action. Can those counts recover which two realizations count together?

<!-- page -->

## 259.7 The finite reference of the absolute shtuka

To answer, consider the reference $\beta$ in the proposed absolute shtuka studied in Addendum 258. The coefficient prime here is $\ell=2$. The prime 7 supplied the Frobenius action. The two roles are independent.

A flag is a nested family of cuts. The reference uses two readings with different weights. At level $n=2$ and depth $t=1$, code $+$ by 0 and $-$ by 1. With digit values $i,j$ for the first and second signs, respectively, put $z=2i+j$. Thus $A,B,C,D$ receive labels $0,1,2,3$. The reference reads

$$
(z\bmod 2,\lfloor z/2\rfloor)=(j,i)
\quad\text{with weights}\quad (-1,0).
$$

At coefficient threshold $a\le-1$ both digits must agree. For $-1<a\le0$ only the high digit must agree. For $a>0$ no agreement is required. The middle range tests row membership. Relabeling $B$ and $C$ exchanges the digits and makes the columns the high reading. Writing $q_r,q_c$ for agreement on the respective signs, the reference and its relabeling in a chart system $S$ are

$$
\beta_r=\beta_{2,1}=\operatorname{chart}_S((q_c,q_r),(-1,0)),\qquad
\beta_c=\operatorname{chart}_S((q_r,q_c),(-1,0)).
$$

**Proposition 259.5.** Under the proposed chart laws, renaming the two positions within either class leaves the flag unchanged. The row and column flags differ.

**Proof.** A change of labels within a class preserves all three agreement tests. Congruence of charts therefore preserves the flag.

To distinguish the two flags, use a second threshold, the cut on the chart score. The chart law supplies independent centered Gaussian coordinates $G_i,G_j$ with common variance $\ln 2$. The scores are $-G_j$ for the row flag and $-G_i$ for the column flag. At cut zero, the respective events are

$$
E_r=\{G_j\le0\},\qquad E_c=\{G_i\le0\}.
$$

Symmetry gives probability $1/2$ to each event. Independence gives probability $1/4$ to their intersection. The event law identifies probability with rank and intersection with meet. Consequently

$$
\operatorname{rk}\beta_r(0)=\operatorname{rk}\beta_c(0)=\tfrac12,
\qquad \operatorname{rk}(\beta_r(0)\wedge\beta_c(0))=\tfrac14.
$$

Equal cuts would have a meet of rank $1/2$. Thus $\beta_r\ne\beta_c$. $\square$

The two Gaussian signs belong to the reference chart. The root signs label arithmetic choices. The rank calculation and the four-position count agree through their common incidence pattern. The quarter in the figure is the rank of a meet.

<!-- page -->

## 259.8 What an entire signal can miss

A third detector reports whether the two signs agree. Put $d=rc$. There are now three possible partners for $A$ and three corresponding readings.

| Reading | Classes | Update on signs | Record from $A$ |
|:--|:--|:--|:--|
| First sign $r$ | $AB,CD$ | Keep | $+,+,+,+,\ldots$ |
| Second sign $c$ | $AC,BD$ | Reverse | $+,-,+,-,\ldots$ |
| Agreement $d$ | $AD,BC$ | Reverse | $+,-,+,-,\ldots$ |

**Theorem 259.6.** The second-sign and agreement detectors have identical complete records from $A$ and identical distributions of complete records under uniform initialization. Under the chart laws their flags differ. For every balanced binary reading $q$, a test using single exchanges recovers the partition exactly.

**Proof.** Write $H_q(x)=(q(g^n x))_{n\ge0}$ and let $p$ exchange only $C$ and $D$. Then $c(x)=d(px)$. Both readings reverse at every step, so

$$
H_c(x)=H_d(px)\qquad\text{for every }x.
$$

The permutation $p$ fixes $A$ and preserves uniform sampling. It pairs the entire records, including every finite prefix. For each detector, two initial states give each possible record. One bit fixes the complete record of that detector. A periodic signal can continue indefinitely without yielding any additional bits about the initial state.

Write $\beta_d$ for the flag with agreement as its high reading and $\tau_{xy}$ for the exchange of $x,y$ alone. Exchanging $A,B$ fixes the rows and interchanges the other two partitions. Exchanging $A,C$ fixes the columns and interchanges the other two. If $\beta_d$ equaled either of the first two flags, one of these exchanges would force $\beta_r=\beta_c$, contradicting Proposition 259.5.

Every balanced partition pairs $A$ with exactly one of $B,C,D$. An exchange within a pair preserves that partition. An exchange across pairs carries it to one of the other two. Transport of the three distinct flags now gives

$$
\boxed{q(x)=q(y)\quad\Longleftrightarrow\quad
\tau_{xy}\beta_q=\beta_q.}
$$

In particular $\tau_{AC}$ fixes $\beta_c$ and changes $\beta_d$. $\square$

The update $g=(A\,B)(C\,D)$ exchanges two pairs of positions simultaneously. It fixes the row partition and exchanges the columns as whole classes. Both flags survive. Reversing a sign and changing which realizations belong together are different operations.


<!-- page -->

## 259.9 A second arithmetic comparison

The agreement reading has an arithmetic meaning. The product $xy$ is a square root of 6 and has sign $d$. Its character is $\chi_{24}=\chi_8\chi_{12}$. The two alternating readings agree at every power of 7. At 5, the squares are $0,1,4$ and $6\equiv1$. Thus

$$
\begin{array}{c|cc|cc}
p&\chi_{12}(p)&\chi_{24}(p)&L_p(\chi_{12},T)&L_p(\chi_{24},T)\\
\hline
7&-1&-1&(1+T)^{-1}&(1+T)^{-1}\\
5&-1&+1&(1+T)^{-1}&(1-T)^{-1}
\end{array}
$$

At 5, Frobenius reverses both individual signs and preserves agreement. Indeed, $x^5=4x=-x$ and $y^5=9y=-y$ in characteristic 5, so $(xy)^5=xy$. A second prime separates two characters that no number of iterations at 7 can distinguish. A single exchange and a second prime supply different tests of the same ambiguity.

## 259.10 In what sense is R²D prior?

The same decision underlies statistical physics and the Langlands example in this figure. Boltzmann’s multiplicity asks how many realizations count together. The finite reference in the proposed absolute shtuka retains *which* realizations count together. R²D places that decision before the numerical count and before its arithmetic representation.

Four projections of enclosing multiplicity appear on both sides of the figure. **Geometry** tells us which classes intersect. **Information** compares the possibilities before and after a distinction. **Computation** asks whether a replacement gives a well-defined next class. **Frequency** tells us how a distinction returns under repeated replacement. The information calculation uses a sampling law. Dynamics requires a replacement rule. A clock converts cycles to physical units.

**The priority is structural.** Given the chart laws, the enclosing classification determines the finite reference flag. Given the flag and its relabeling action, we can recover the classification. The construction `GalRep.shtuka` uses that reference through its tensor and spread operations. The full absolute shtuka requires further structure, including coefficient arithmetic, a representation and lattice conditions. The recovery proved here holds at the reference stage.

**A complete record of alternation can still leave one question unanswered. Does $A$ count with $C$ or with $D$? The enclosure answers it.**

<!-- page -->

## 259.11 Proof scope and sources

The accompanying Lean 4.19.0 project checks 150 named theorems and supporting lemmas using the standard library. The central statements apply to arbitrary iteration counts. The independent Python calculations give finite examples of those results.

**Enclosure and counting.** The proofs of Propositions 259.1 and 259.2 are `Enclosure.exists_unique_update` and `Enclosure.computation_iff`. `Counts.classify` exhausts the balanced binary readings up to a change of class names. `Counts.compose` and `Counts.joint_bits` verify the exact integer relation $N=W2^b$. The entropy calculation substitutes a verified fiber size into Boltzmann’s formula. The logarithmic and physical interpretation is given in the text.

The counterexample in §259.4 is checked in `Enclosure.no_singleton_rule`. That detector supplies a valid observation even though the observation fails to determine its own next value.

**Arithmetic.** The field calculation is `FF.seventh_power`. The proof at every iteration is `Bridge.joint_transport`. Fixed classes are counted in `Bridge.trace_from_returns`. The formal series identities at 7 and 5 are proved in `Local.observed_factors` and `Bridge.other_prime`. The identification of the two characters with quadratic fields uses classical reciprocity.

**Reference and observation.** `Thresholds.all_thresholds` compares the coefficient tests. `Reference.zero_cut_ranks` uses the fair independent sign masses and the event-to-rank identities supplied by the chart law. Section 259.7 gives the Gaussian argument.

**Recovery.** The theorems `MainResult.no_reconstruction` and `MainResult.passive_and_active` distinguish recovery from a time series and recovery by exchanges. The project states the required chart hypotheses explicitly. No inverse to the later spread operation is assumed.

## Sources

- J. E. Baker and J. A. Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458). See also J. E. Baker, [Addendum 251](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-251-what-must-langlands-preserve.md) on class returns, [Addendum 253](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-253-the-geometry-of-compatible-replacements.md) on incidence and entropy, and [Addendum 258](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-258-enclosing-multiplicity-and-the-absolute-shtuka.md) on finite reference flags.
- Chao Li, [Eilenberg lectures, Example 4](https://www.math.columbia.edu/~chaoli/docs/EilenbergLectures.html), on quadratic characters. Paul Garrett, [Artin L-functions](https://www-users.cse.umn.edu/~garrett/m/v/artin_L_functions.pdf), p. 1, on Frobenius and local factors.
- `constantterm/gln`, `Challenge.lean`, revision `2e2c0bf`. See the [chart laws](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L27890-L27900), [reference definition](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28083-L28084), [construction](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28275-L28283) and [representation specification](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28665-L28689).

[Lean source for Addendum 259](https://github.com/r2dscience/r2d-lean/blob/main/Addendum259/R2D/MainResult.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum259/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum259/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addendum259/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addendum259/R2D-Addendum-259.pdf)
