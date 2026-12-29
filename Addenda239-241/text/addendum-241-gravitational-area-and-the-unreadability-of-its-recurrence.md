---
r2d_id: "addendum-241"
title: "R²D Addendum 241 — Gravitational Area and the Unreadability of Its Recurrence"
subtitle: "When a readable change would count a hidden return"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 241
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

**If the area of a horizon increased by one identifiable unit every time an enclosing occurrence was completed, the area would count those occurrences.** With the local closure count also available, the observer could recover the directed recurrence whose loss defines the gravitational readability horizon. We give the exact conditions for this obstruction, construct two passages with the same initial and final areas and determine which additional observation separates them.

## 241.1. Four closures and one missing reading

Consider a record of four local closures. Between the opening and closing readings the multiplicity at the receiving boundary has increased fourfold. How many enclosing occurrences were completed?

![Four local closures span both passages. One enclosing occurrence gives a factor four above. Two give a factor two each below. The endpoints coincide. The record omits the intermediate reading.](figures/addenda-239-241/passage.png)

The upper passage gives one. The lower gives two. Cover the interior and keep the same final realization. In either case the area change in the common horizon calibration is $4\ell_P^2\ln 4$.

The intermediate level exists in both descriptions. The missing distinction is whether the passage occupied it. Section 241.6 constructs every assignment in the figure.

## 241.2. The recurrence the observer cannot recover

Fix an observing boundary, a comparison interval and the rule for recognizing a completed occurrence. For each admitted history $h$ let $L(h)>0$ count local closures at the horizon boundary and $N(h)\ge0$ the directed enclosing occurrences in the same comparison. In the notation of [Part III, §§9.7–8](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/canon/part-iii.md#L4328-L4352),

$$
  \rho(h)=\rho_{H+1\mid H}(h)
  =\frac{N(h)}{L(h)} .
  \qquad (241.1)
$$

Let $Q(h)$ contain **every** surviving reading. Include the area, any accessible starting reference, clocks, stored observations and any usable trace of intermediate states. A local clock need not count the particular closures in $L$. We will say explicitly when $L$ is recoverable.

**Theorem 241.1 (Complete record).** The directed recurrence is unreadable exactly when two admitted histories $h,k$ satisfy

$$
 \begin{aligned}
 Q(h)&=Q(k),\\
 N(h)L(k)&\ne N(k)L(h).
 \end{aligned}\qquad (241.2)
$$

**Proof.** A rule evaluated on equal records gives equal answers. Conversely, if no such pair exists, choose one history for each attained record and assign its ratio. Cross multiplication proves that every other history with this record gives the same ratio. $\square$

This applies the test of [Addendum 185, §§8–9](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L250-L275) to the directed recurrence. It concerns exact determination from the admitted records. A failed attempt to count the occurrences directly leaves open an indirect determination from area.

### Which of the two counts can be hidden?

If $Q$ determines $L$, the second condition in (241.2) reduces to $N(h)\ne N(k)$. Without that premise even a perfect count of enclosing occurrences can leave the ratio unresolved. One enclosing occurrence among four local closures and one among eight give the same numerator and different recurrence ratios.

## 241.3. Two places to lose a distinction

At each step in Addendum 240 a source pair consists of a current realization and one permitted continuation. The mean $\mu$ counts how many such pairs acquire one native identity on average. The observer may have access to only part of that identity. To see the difference, let the four source pairs be $(a,b)$ with both entries binary. Retain all four as distinct native realizations. Let the exterior reading give $a$ and let the directed recurrence be $(1+b)/4$.

![The four pairs remain distinct at the receiving boundary. Each exterior answer identifies two native realizations of different recurrence ratios.](figures/addenda-239-241/observer.png)

The exterior reader can distinguish the two values of $a$. Neither value determines the recurrence. Nevertheless the native map is one-to-one and $\mu=1$. This finite comparison fixes the location of the loss. It makes no physical assignment to either binary mark.

**Proposition 241.2 (Loss at the native cut).** Suppose instead that the hidden distinction is defined on the $pW$ source pairs of (240.1) and already fails to be recoverable from their $W'$ receiving identities. Then

$$
 \mu\ge 1+\frac{1}{W'}.
 \qquad (241.3)
$$

**Proof.** At least one receiving identity has two different sources. All others have at least one. Thus $pW\ge W'+1$. Divide by $W'$. $\square$

If every receiving identity must admit at least $t$ distinct values of the hidden quantity, then $pW\ge tW'$ and $W'/W\le p/t$. At $t=p=2$ this precludes growth. The horizon condition in (241.2) requires only one indistinguishable pair in the observer's record. Applying a uniform bound at every native identity requires more.

## 241.4. When area becomes a counter

Return to the two endpoints. For a horizon multiplicity in the common calibration of [Addendum 202, §5](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.md#L210-L258), write the dimensionless change as

$$
 D(h)=\ln\frac{W_{\rm end}(h)}{W_{\rm start}(h)}
     =\frac{\mathcal A_{\rm end}(h)-\mathcal A_{\rm start}(h)}
            {4\ell_P^2}.
 \qquad (241.4)
$$

This identification concerns the multiplicity of comparable horizon states. [Part III, §§9.19–21](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/canon/part-iii.md#L4522-L4562) distinguishes that quantity from the existing background and from background production. The formula supplies no rule assigning an increment to one occurrence.

**Theorem 241.3 (Area as a counter).** Suppose $Q$ determines $L$ and $D$. Let a single nonzero $g$ satisfy $D(h)=gN(h)$ for **every** admitted history. Then $Q$ determines $\rho$.

**Proof.** Equal records give equal changes. Cancelling $g$ gives equal enclosing counts. The denominators also agree. Explicitly,

$$
 \boxed{\rho(h)=
 \frac{\mathcal A_{\rm end}(h)-\mathcal A_{\rm start}(h)}
      {4\ell_P^2 L(h)\,g}.}
 \qquad (241.5)
$$

The uniqueness argument requires a common nonzero $g$. Using the displayed formula as a numerical instrument also requires its calibration. $\square$

### The consequence for one area quantum

Suppose one directed enclosing occurrence always adds exactly one quantum of area $a>0$ and that these occurrences account for the entire area change. Take $g=a/(4\ell_P^2)$. In particular, one doubling per occurrence gives $g=\ln 2$.

Under the two readability premises, either rule recovers the recurrence. If the horizon test (241.2) holds, at least one premise of that interpretation must fail. The conclusion leaves open a discrete spectrum of allowed areas.

## 241.5. The relationship retained by area

Allow the identification to vary. On a passage with $N>0$, suppose each directed occurrence supplies one change of the receiving count in (240.2), each current realization has the same $p$ alternatives, and these changes account for the entire endpoint comparison. This is the proposed link between occurrences and the state count. The observer need not see any single step.

At step $i$ let $\mu_i$ be the arithmetic mean of the numbers of pairs in its identification classes. For the whole passage define

$$
 \bar\mu=\left(\prod_{i=1}^{N}\mu_i\right)^{1/N}.
 \qquad (241.6)
$$

**Theorem 241.4 (Recurrence and mean identification).** Under these hypotheses,

$$
 \boxed{\frac{\Delta\mathcal A_H}{4\ell_P^2 L}
       =\rho\,\ln\frac{p}{\bar\mu}.}
 \qquad (241.7)
$$

On any family with a common $p$, readable $L$ and readable nonzero $D$, the record determines $\rho$ **if and only if** it determines $\bar\mu$.

**Proof.** Multiply the step ratios. All intermediate multiplicities cancel, giving $D=N\ln p-\sum_i\ln\mu_i=N\ln(p/\bar\mu)$. Divide by $L$. For two histories agreeing on $Q$, both $L$ and $D$ agree. Either of the relations

$$
 \ln\bar\mu=\ln p-\frac{D}{N},
 \qquad N=\frac{D}{\ln p-\ln\bar\mu}
 \qquad (241.8)
$$

determines one reading from the other. Nonzero $D$ permits the second division. Apply (241.2). $\square$

### A test using whole counts alone

Let $R=W_{\rm end}/W_{\rm start}\ne1$. The product of the means on a passage of length $n$ is $p^n/R$. For two passages of lengths $n,m>0$ at the same $R$, equality of their geometric means is equivalent to
$$
 (p^n/R)^m=(p^m/R)^n \quad\Longleftrightarrow\quad R^n=R^m.
$$
This forces $n=m$. Clearing denominators tests the equivalence with integers before any area calibration.

For $D>0$ the longer tally requires a larger $\bar\mu$. For $D=0$ every positive tally gives $\bar\mu=p$. With variable branching the formula instead uses the average of $\ln p_i$ in place of $\ln p$.

## 241.6. Two passages through a discrete spectrum

We now supply the complete assignments promised in §241.1. Give each current realization eight alternatives $u=0,\ldots,7$ at an enclosing occurrence. The enclosing comparison admits two schedules. Each starts from one realization. The eight choices apply within each schedule. The local return restores its own alternatives. The changing counts belong to the receiving boundary.

**Passage A.** At the fourth local closure form $y=\lfloor u/2\rfloor$. Each of the four possible values of $y$ has two sources. The mean is two.

**Passage B.** At the second local closure form $x=\lfloor u/4\rfloor$. At the fourth take a fresh $v=0,\ldots,7$ and form $y=2x+\lfloor v/4\rfloor$. The first comparison has two results with four sources each. The second has four results with four sources each. Each terminal $y$ admits sixteen ordered histories $(u,v)$.

| Reading | Passage A | Passage B |
|:---|---:|---:|
| Local closures $L$ | 4 | 4 |
| Enclosing occurrences $N$ | 1 | 2 |
| Successive multiplicities | $1,4$ | $1,2,4$ |
| Mean $\bar\mu$ | 2 | 4 |
| Directed recurrence $\rho$ | $1/4$ | $1/2$ |
| $D/L$ | $\ln 4/4$ | $\ln 2/2$ |

Take $Q=(W_{\rm start},W_{\rm end},L,y)$ with no intermediate record. Each of the four identical terminal answers can accompany either recurrence. For example $u=5$ in A and $(u,v)=(4,1)$ in B both give $y=2$. Recording whether an enclosing occurrence had been completed by the second closure separates the schedules.

An unchanged common factor multiplying all three multiplicities gives the same ratios at any whole starting size. Both passages lie on levels spaced by $\ln 2$ in the log count. A crosses two spacings at once. B visits the level between them. This is an exact counting example and a conditional area reading. It supplies no black-hole transition law.

## 241.7. Would a variable increment hide the count?

Fix a starting level $s$ and a rule $F$ for obtaining the next level. It may assign a different increment at every size. Suppose the state used by $F$ is fully specified, with no additional history or input needed. After $N$ occurrences the endpoint is $F^N(s)$.

**Theorem 241.5 (Recovery along a changing sequence).** Suppose the record determines the origin, the endpoint and $L$. If successive levels strictly increase, or strictly decrease, along each admitted passage under a common rule, the record determines $\rho$.

**Proof.** Two histories with the same record begin at the same level. If one has fewer occurrences, its entire sequence is an initial segment of the longer one. Strict progression on that longer sequence makes its two proposed endpoints different. This contradicts equality of records. $\square$

Even without strict progression, equal endpoints after $i<j$ iterations of the same rule from the same origin imply
$$
 F^{i+t}(s)=F^{j+t}(s)\quad\text{for every }t\ge0
 \qquad (241.9)
$$
where the iterates are defined. Apply the same rule another $t$ times. A deterministic return to the same level thus has consequences for every subsequent comparison.

A varying $\mu_i$ can therefore coexist with a readable tally. If the current level alone fixes $\mu_i$ at a common $p$, and $p>\mu_i$ at every step, the next level is fixed and strictly larger. Hiding the tally then requires a failure of some other premise.

### What the intermediate reading settles

In §241.6 the next level from one can be either two or four. The enclosing schedule is missing from the proposed state. Retaining the schedule resolves the ambiguity.

[Addendum 215, Theorem 215.11](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-215-the-form-of-an-orbit.md#L446-L476) finds the corresponding problem in an orbit. A second mark can remain fixed at each lap or reverse each time. Two ordinary laps then count as two joint returns or one. An intermediate observation of the mark separates them. A common final position leaves the missing comparison undecided.

## 241.8. How accurately must the area be read?

Let $a\ne0$ be the signed area change assigned to each occurrence, with $\Delta\mathcal A=aN$ throughout. Suppose the true area changes consistent with any one reported record span a width at most $w$. This width must account for uncertainty in both the starting and ending readings.

**Theorem 241.6 (Resolution).** For two histories with equal reported records,

$$
 |N(h)-N(k)|\,|a|\le w.
 \qquad (241.10)
$$

Thus $w<|a|$ suffices for recovery of the tally. With readable $L$ this recovers the directed recurrence. The strict bound is sharp as a guarantee over all such reporting rules.

**Proof.** Subtract the two true changes. For sharpness let a single record admit the two changes $a$ and $2a$, with $L=4$ in both cases. Its width is $|a|$, and the two ratios differ. $\square$

Width at least one step permits ambiguity. Other surviving records may still distinguish the passages. Even exact final area can fail when the starting area is unavailable. Changes of one and two steps from different origins can reach the same final level.

### What the horizon requires

With the same branching, a readable nonzero area change and a readable local tally, **the horizon requires the mean identification to be unreadable as well**. Otherwise Theorem 241.4 recovers the recurrence. The restriction concerns which values can be told apart. The horizon alone assigns no numerical value to $\mu$.

### The physical test

Specify independently what qualifies as one enclosing occurrence. Determine whether the observer can compare the same two area references and count the relevant local closures. Then test whether unequal enclosing tallies ever agree on the complete surviving record. The result depends on all three identifications.

**An area can preserve the consequence of replacement while losing its tally. A resolvable, exclusive, fixed mark for each hidden occurrence would restore that tally.** Under the conditions of Theorem 241.3 it would also restore the recurrence.

**Formal verification.** Readability, Gains, ExactMean and Passages prove the record criterion, gain identities, whole-count test, examples and recovery results. The proof guide separates the analytic and physical assumptions.
