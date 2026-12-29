---
r2d_id: "addendum-242"
title: "R²D Addendum 242 — The Incompatibility of Quantum and Gravitational Readability"
subtitle: "How two energy spacings can count an unseen return"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 242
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

**An observer can recover how often an enclosing cycle was completed without witnessing a single completion.** If one quantum spacing measures that cycle and another measures the local cycle under the same calibration, their ratio gives the directed recurrence. A gravitational readability horizon excludes this joint reading. We determine when a sequence of equally spaced energy readings can still conceal the recurrence and which additional comparisons recover it.

## 242.1. The missing level

An instrument reports the energies $0,2,4,6,8$. How much energy does one additional occupation require?

![Two comparisons return identical readings at 0, 2, 4, 6 and 8. In A the native spacing is one and the test advances twice. In B the native spacing is two and the test advances once.](figures/addendum-242/242-levels.png)

In A the instrument passes over an allowed level at every advance. In B it visits every level. Repeating the test gives the same record in both cases for as long as the two rules apply.

Now suppose the enclosing count determines the energy of one additional occupation. The two records can agree even when one history contains twice as many enclosing returns as the other. We need to know what the instrument has counted as **one**.

## 242.2. The recurrence at issue

At a black-hole horizon an exterior observer can read the area. In R²D the unresolved comparison concerns how often the enclosing relation completes a cycle relative to a local closure. Fix the observing boundary, one representative local closure and one comparison domain. Write

$$
 \rho=\rho_{H+1\mid H}=\frac{N}{L},
 \qquad L>0 .
 \qquad (242.1)
$$

Here $L$ counts completed local closures and $N$ counts completed directed enclosing occurrences. The enclosing relation defines which local realizations belong to one occurrence. [Part I, §3.7](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-i.md#L1651-L1693) specifies the two whole counts.

Let $Q(x)$ include everything the observer can use in an admitted history $x$. Include the area, clocks, references and the responses to every comparison available under the stated conditions. A quantity is readable when it agrees on any two histories with the same $Q$. By [Addendum 185, §§8–9](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L250-L275), unreadability of the directed recurrence requires a pair with

$$
 Q(x)=Q(y),\qquad N(x)L(y)\ne N(y)L(x).
 \qquad (242.2)
$$

At the gravitational horizon this loss accompanies readable enclosing distinguishability. At the blackbody quantum horizon, [Part III, §9.27](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L4634-L4667) retains the subordinate frequency and repeatable occupancy while the subordinate geometry becomes inaccessible. The incompatibility concerns **the same recurrence for the same observer**. A local clock can remain readable while the enclosing recurrence is lost.

### What does the quantum number count?

For a class that can be occupied repeatedly, [Part III, §4.21](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L1849-L1869) gives

$$
 E_m-E_0=mhf,\qquad m=0,1,2,\ldots .
 \qquad (242.3)
$$

Here $E_0$ is the reference energy and $m$ counts occupations of the class. The frequency $f$ describes what recurs. The same class can be occupied twice while its frequency stays fixed. Conversely, a single occupation can belong to either of two classes with different frequencies. We must identify the class before using its energy spacing as a clock.

## 242.3. Two spacings recover the recurrence

Give the proposed quantum description its strongest direct connection to gravity. Let $f_H$ measure the directed enclosing recurrence of (242.1) and $f_L$ the recurrence of the selected local closure. Use whole cycles over a common interval $T>0$, with one counted completion per cycle. Then

$$
 f_H=N/T,\qquad f_L=L/T .
 \qquad (242.4)
$$

These are the cycle identifications of [Part III, §2.9](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L625-L636). Their application to the proposed enclosing mode is a hypothesis. We test the consequences of that assignment.

**Theorem 242.1 (Incompatibility).** Suppose the energy differences for one additional occupation of the two classes are $\Delta E_H=hf_H$ and $\Delta E_L=hf_L$ with a common $h>0$. For any family of histories on which these assignments hold,

$$
 \boxed{\displaystyle \rho=\frac{\Delta E_H}{\Delta E_L}.}
 \qquad (242.5)
$$

The ratio of elementary spacings is readable exactly when the directed recurrence is readable. At a gravitational readability horizon the ratio must therefore be unreadable.

**Proof.** Put $u=h/T$. Subtracting adjacent energies in (242.3) cancels each baseline and starting occupation. The two elementary spacings are $Nu$ and $Lu$. Thus $L\Delta E_H=N\Delta E_L$. The same identity holds in a second history even if its common scale differs. Equality of the two spacing ratios is exactly $N(x)L(y)=N(y)L(x)$. Apply (242.2). $\square$

### What the observer needs

It suffices to compare the spacings. The observer need never reconstruct $h$, the elapsed time, the absolute occupation numbers or even the local tally separately. An enclosing spacing one quarter of the local spacing already supplies one enclosing completion per four local cycles.

This gives a route to recovery independent of area. [Addendum 241, Theorem 241.3](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md#L97-L116) used a fixed area increment for each occurrence. Here the two energy comparisons can supply the recurrence even if no occurrence leaves a fixed area increment.

## 242.4. When the instrument skips levels

Suppose one observed energy change spans $a$ enclosing occupation steps and a second spans $b$ local occupation steps. Assume both changes are increases, with $a,b>0$, and each elementary spacing stays fixed through its comparison. The observed changes are

$$
 G_H=a\Delta E_H,\qquad G_L=b\Delta E_L .
 \qquad (242.6)
$$

Write $R=G_H/G_L$ for the observed ratio and $s=a/b$ for the ratio of the two step counts. The reading becomes

$$
 \boxed{R=s\rho.}
 \qquad (242.7)
$$

**Theorem 242.2 (Relative step counts).** Suppose $R$ is readable and positive. Then $\rho$ is readable if and only if $s$ is readable.

**Proof.** Take any two histories with the same complete record. They have the same positive $R$. The equation $s(x)\rho(x)=s(y)\rho(y)$ gives
$$
 \rho(x)=\rho(y)\quad\Longleftrightarrow\quad s(x)=s(y).
$$
The equivalence holds on every attained record. $\square$

### The same number of steps suffices

If the comparison requires $a=b$, each observed change may pass over any number of intermediate levels. The ratio still gives $\rho$. The common step count can even vary from one history to the next.

If the enclosing test advances twice for every local advance, the observed ratio is $2\rho$. A known two-to-one rule still recovers the recurrence. The ambiguity enters when the same record permits different ratios of step counts.

**Corollary 242.2.1.** At a gravitational readability horizon with a readable positive $R$, the complete record must leave the relative step count $s$ unresolved. An observer who can establish that the two changes always span equal numbers of steps has already resolved it.

The positivity condition matters. At $R=0$ with positive step counts, (242.7) fixes $\rho=0$ and leaves $s$ open.

## 242.5. Two histories with the same entire record

Return to the four local closures in [Addendum 241, §6](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md#L159-L178). In A a single enclosing occurrence multiplies the receiving multiplicity by four. In B each of two occurrences doubles it. Either history can end with any of the same four final realizations.

Keep the same initial and final multiplicities, local tally and final realization. The observer has no intermediate area reading. Add the following energy tests to the record. Give the histories the same scale $u$ from §242.3. In A each enclosing test advances the occupation by two. In B it advances by one. The local comparison spans one occupation in both.

| Quantity | History A | History B |
|:---|---:|---:|
| Successive multiplicities | $1,4$ | $1,2,4$ |
| Directed recurrence $\rho$ | $1/4$ | $1/2$ |
| Elementary enclosing spacing $\Delta E_H$ | $u$ | $2u$ |
| Elementary local spacing $\Delta E_L$ | $4u$ | $4u$ |
| Occupation steps $a,b$ | $2,1$ | $1,1$ |
| Observed changes $G_H,G_L$ | $2u,4u$ | $2u,4u$ |
| Observed ratio $R$ | $1/2$ | $1/2$ |

**Proposition 242.3 (Repeated comparison).** Suppose the test can be repeated from a common energy origin with the same response rule. Even the complete sequence of these readings fails to distinguish the two recurrences.

**Proof.** At test number $r$ the enclosing energy above the origin is $2ru$ in A and $2ru$ in B. The local responses also agree. All other surviving readings agree by construction. Equation (242.2) applies for each possible final realization. $\square$

Here $r$ counts energy tests. Each test uses the same cycle assignment. The original passage still contains four local closures, however often we repeat the test.

One test that advances the enclosing occupation by exactly one in both histories would give $u$ or $2u$. It would separate the histories immediately. This is a finite compatibility example with an added response rule. Whether such a rule is physically available must be determined independently.

## 242.6. Which occupations the enclosure permits

Hold fixed all readings except one energy measurement, including $L$ and the local reference $\Delta E_L$. Suppose the energy is measured from its reference level. From (242.3) and (242.5) the observer can form a whole number

$$
 Y=L\,\frac{E_m-E_0}{\Delta E_L}=Nm.
 \qquad (242.8)
$$

For each candidate $N$, let $S_N$ be the positive occupations the enclosing comparison permits with those other readings. It is the enclosure that supplies these sets.

**Theorem 242.4 (Separation by an energy reading).** The additional reading determines the recurrence throughout this comparison exactly when the sets $N S_N=\{Nm:m\in S_N\}$ for different candidate counts are pairwise disjoint.

**Proof.** A shared value gives one complete record with two counts. Disjoint sets assign a unique count to each attained value. Since $L$ is fixed and positive, different counts give different recurrences. $\square$

### The first common reading

Take two positive candidate counts $N,K$. If both admit every positive occupation, choose $m=K$ and $n=N$. The product $NK$ already gives an overlap. The first overlap can occur earlier.

**Proposition 242.5.** Write $g=\gcd(N,K)$. The first common positive value is $NK/g$. If both counts admit exactly the occupations $1,\ldots,B$, overlap occurs precisely when

$$
 B\ \ge\ \max\{K/g,N/g\}.
 \qquad (242.9)
$$

**Proof.** The equality $Nm=Kn$ reduces to $(N/g)m=(K/g)n$. The two reduced factors are coprime. All positive solutions are $m=tK/g,\ n=tN/g$ for positive integers $t$. The smallest pair has $t=1$. $\square$

In §242.5 a restriction to $m=1$ would separate the counts one and two. Admitting the second occupation makes their first common reading possible. A shared zero level would supply no frequency comparison.

## 242.7. Finding a unit from two larger changes

A single elementary transition can be inaccessible even when the observer can establish its size. For a fixed positive $N$, take two upward energy changes, each normalized as in (242.8). Let their positive occupation differences be $a$ and $c$. The two readings are

$$
 X=Na,\qquad Y=Nc.
 \qquad (242.10)
$$

![Two normalized changes of 4 and 6 admit a unit of 1 with step counts 4 and 6, or a unit of 2 with step counts 2 and 3. Only the second pair of step counts is coprime.](figures/addendum-242/242-common-unit.png)

**Theorem 242.6 (Recovery from two changes).** If every positive combination of step counts is allowed and no further restriction is imposed, the possible values of $N$ are exactly the positive divisors of $\gcd(X,Y)$. If instead the enclosing comparison guarantees $\gcd(a,c)=1$, there is exactly one candidate,

$$
 \boxed{N=\gcd(X,Y).}
 \qquad (242.11)
$$

**Proof.** Every candidate divides both readings. Every common divisor supplies positive integer step counts by division. Finally $\gcd(Na,Nc)=N\gcd(a,c)$. Dividing both readings by their greatest common divisor gives a coprime pair. $\square$

For readings four and six the two possible counts are one and two. A guarantee that the two tests share no common step factor greater than one selects two. The tests then span two and three steps. Neither spans one.

Coprimality must be established by the comparison. The readings four and six alone leave both answers available. In the first history the smallest observed change is four, the greatest common divisor is two and the elementary change is one.

## 242.8. What area and energy preserve together

[Addendum 241, Theorem 241.4](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md#L118-L157) lets us compare the two readings directly. At each enclosing occurrence let every current realization admit $p$ alternatives. Let $\mu_i$ be the mean number of continuation pairs identified as one receiving realization at that step. Write $\bar\mu$ for the geometric mean of the $\mu_i$ over the passage.

Assume the steps account for the entire change in the receiving multiplicity and use the same horizon calibration at both endpoints. Put

$$
 D=\frac{\Delta\mathcal A_H}{4\ell_P^2}
   =\ln\frac{W_{\rm end}}{W_{\rm start}} .
$$

The area change per local closure and the observed ratio of gaps give

$$
 \frac{D}{L}=\rho\ln\frac p{\bar\mu},
 \qquad R=\rho\,\frac ab .
 \qquad (242.12)
$$

**Theorem 242.7 (Joint reading).** Suppose the observer can read $L$, $D$ and a positive $R$. The record then determines

$$
 \boxed{\frac{D}{LR}=\frac ba\ln\frac p{\bar\mu}.}
 \qquad (242.13)
$$

For fixed $p$ and $D\ne0$, recovery of any one of $\rho$, $\bar\mu$ or $a/b$ is equivalent to recovery of the other two.

**Proof.** Divide the two readings in (242.12). Theorem 242.2 equates recovery of $\rho$ and $a/b$. For any two histories with the same record, $\ln\bar\mu=\ln p-D/(L\rho)$ fixes $\bar\mu$ from $\rho$. Since $D\ne0$, the same equation fixes $\rho$ from $\bar\mu$. $\square$

For the two histories of §242.5, Addendum 241 gives $p=8$, with $\bar\mu=2$ in A and $\bar\mu=4$ in B. The joint reading is

$$
 \frac12\ln(8/2)=\ln(8/4)=\ln 2 .
$$

The area and the repeated energy measurements together preserve this exact value. They leave open whether there was one enclosing occurrence or two.

## 242.9. The physical meaning of the incompatibility

Suppose we identify gravity itself with the enclosing recurrence. The question then becomes **which clock a proposed gravitational quantum supplies**.

A spectral frequency can be measured even when transitions between the two states are rare. [Part III, §5.13](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L2261-L2279) distinguishes the frequency associated with an energy difference from the rate at which the transition occurs. At a gravitational horizon, [Addendum 049, §36](https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-049-horizon-branch-distinguishability-occurs-before-hawking-recurrence.md#L947-L966) makes the corresponding distinction for the thermal frequency associated with Hawking radiation. Reading that frequency alone leaves open the directed recurrence of (242.1).

### A test for a proposed gravitational quantum

First specify what completes one local cycle and one enclosing occurrence. Identify the two frequencies with those cycles on the same comparison domain. Then establish how many elementary occupations the accessible changes represent relative to one another. Include every reference and comparison used to do this in the observer's record.

If those tests give a positive gap ratio $R$ and a step ratio $s$, then

$$
 \rho=R/s .
$$

That observer can recover the enclosing recurrence. The gravitational readability condition fails for that same comparison. If another observer can establish the step ratio only by acquiring an additional reference, the two observers have different records. Each must be evaluated on its own.

### The conclusion for quantized gravity

**R²D excludes a quantum reading that recovers the very recurrence concealed at a gravitational horizon.** The exclusion applies even if the observer never sees a single enclosing return. It also applies when both energy measurements pass over intermediate levels in a known proportion.

Discrete admissible occupations and a perfectly regular series of energy changes can coexist with gravitational unreadability. The two histories of §242.5 establish this directly. What separates the two histories is a test that fixes the relative number of occupations spanned by the two changes.

**Formal verification.** The accompanying Lean development checks the incompatibility, the relative step criterion, the repeated histories, the finite occupation bounds and the joint reading with Addendum 241. The proof guide identifies the physical assignments used in each argument.
