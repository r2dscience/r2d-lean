---
r2d_id: "addendum-240"
title: "R²D Addendum 240 — The Distinction That Gravitational Quantization Must Preserve"
subtitle: "What remains the same when a replacement is repeated"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 240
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

A local return can restore every available choice while changing the number of possibilities at the receiving boundary. We determine when repeated replacement multiplies that number by a common factor. We distinguish the integer restriction on an indefinitely repeatable factor from the restrictions on the individual passages through which it is realized.

## 240.1. One return at a time

Turn one of three coins over and turn it back. Begin every return with all three heads up. At the turn record whether the first two disagree. Turning either of the first two gives 1. Turning the third gives 0. Both answers remain available after every return, as in [Addendum 207, §4](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-207-occupancy-before-observation.md#L101-L128).

![Four ordered records of two returns give three totals. The two middle records differ in order and agree in total.](figures/addenda-239-241/words.png)

At each depth consider the class of completed passages of that length. Give one receiving realization to each supported word in the first comparison and one to each supported total in the second. Both allow a further return. Appending the same ending to two words of equal total preserves that equality.

After $n$ returns the first comparison admits $2^n$ realizations. The second admits $n+1$, since every total from zero through $n$ occurs. Each additional return doubles the first count. The second increases by one.

**Both comparisons admit exactly the same coin histories. They differ in what the next replacement must distinguish.**

## 240.2. The mean number identified as one

The receiving boundary fixes which assignments count separately. Call the assignments it distinguishes *native realizations*. Let $X$ be the finite nonempty set of $W$ such realizations of a receiving class. Each admits $p\ge1$ continuations, labelled within that realization. Suppose the retained realization and the continuation suffice to assign the next identity. Include any necessary surrounding record in $X$. Let

$$
 F:X\times\{1,\ldots,p\}\longrightarrow Y
 \qquad (240.1)
$$

cover the next class of $W'>0$ realizations. Let $d_y$ count the pairs giving $y$.

**Theorem 240.1.** The mean number of compatible pairs identified as one is

$$
 \mu=\frac{1}{W'}\sum_{y\in Y}d_y
     =\frac{pW}{W'},\qquad
 \boxed{\frac{W'}{W}=\frac p\mu}.
 \qquad (240.2)
$$

At fixed $p$, the multiplier is the same at two replacements exactly when the means agree. It reaches $p$ precisely when each new identity determines its preceding identity and its last alternative.

**Proof.** Each pair occurs in exactly one group. All $W'$ groups are nonempty. Their mean is one exactly when every group has one member. Cross multiplication gives the comparison between steps. $\square$

### Appending one more return

For the total in §240.1, the old total $j$ and the new result $b$ give $j+b$. The two extreme totals have one source each. Each interior total has two. After appending to a word of length $n$, the mean is $2(n+1)/(n+2)$ and the gain is $(n+2)/(n+1)$.

If the first step from one realization distinguishes all $p$ choices, sustained multiplication by that first factor requires unique recovery at every subsequent step. Iterating recovery reconstructs the entire ordered word from the native realization. Observing this realization is a further requirement.

## 240.3. What survives when only totals count

Suppose there are $p$ possible results on each return, one starting realization and no additional source of distinctions. The enclosing relationship may exclude words. Require words with the same totals of each result to have the same receiving identity.

**Theorem 240.2.** For $n$ returns and at least one admitted word,

$$
 1\le W_n\le\binom{n+p-1}{p-1}\le(n+1)^{p-1},
 \qquad
 \lim_{n\to\infty}\frac{\ln W_n}{n}=0 .
 \qquad (240.3)
$$

**Proof.** Place $p-1$ dividers among $n$ marks, allowing empty groups. The group sizes specify the totals uniquely. Choosing the divider positions gives the binomial count. The first $p-1$ totals, each between 0 and $n$, determine the last. This proves the second bound. Divide its logarithm by $n$ and keep $p$ fixed. $\square$

Admitting every word and distinguishing every totals vector attains the binomial bound. The ratio of those successive counts is $(n+p)/(n+1)$. If the enclosure identifies more vectors, the bound still applies even though individual ratios can change irregularly.

### What a sustained increase requires

Now allow the order to matter. Suppose $W_n=r^n$ for $r>1$. Each word determines one receiving realization. Some collection of words with identical totals must then supply at least

$$
 \frac{r^n}{\binom{n+p-1}{p-1}}
 \qquad (240.4)
$$

different receiving realizations. Otherwise summing the numbers available at each total would fail to cover the class.

A receiver can distinguish some consequences of the arrangements without retaining every arrangement. In particular the loss of one directed recurrence comparison at a gravitational horizon supplies no general permission to exchange the order of all returns.

## 240.4. An intermediate realization of a doubling

Give an enclosing comparison 24 complete cases numbered 0 through 23. Every case must retain the answer to the question of whether its number is below 12. At successive cuts group consecutive cases in sixes, fours and threes. Count each group as one local realization of the class at its cut.

![The same 24 cases grouped in sixes, fours and threes. All three partitions separate the first twelve from the second twelve. The middle partition merges cases five and six.](figures/addenda-239-241/partitions.png)

**Proposition 240.3.** Each cut preserves the required answer. The local multiplicities are $4,6,8$. Their product with the respective number of complete cases per realization is always 24.

**Proof.** All three group sizes divide twelve. For case $x$, the three local readings are $\lfloor x/6\rfloor,\lfloor x/4\rfloor,\lfloor x/3\rfloor$. Dividing these readings by $2,3,4$ respectively and taking the integer part always gives $\lfloor x/12\rfloor$. $\square$

A passage through these cuts can be assigned to each of the 24 cases. Cases 5 and 6 share a middle reading and differ at the first cut. The middle reading alone therefore fails a demand to recover the original group. At the final cut, grouping adjacent pairs of readings recovers it. The complete case supplies the correspondence throughout.

This construction applies [Addendum 230, §§1–4](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-230-what-survives-the-same-background-increase.md#L28-L128). It specifies what must survive and permits the regroupings shown. It makes no occupancy prediction for a black hole.

## 240.5. What makes a replacement indivisible?

Strengthen the requirement. Every new realization must recover its predecessor, and each predecessor must have equally many new realizations. With $a$ successors per predecessor, counting the groups gives $W'=aW$.

**Proposition 240.4.** If two successive changes each meet these requirements and their product multiplies $W$ by a prime $q$, one change leaves the count unchanged.

**Proof.** Write the integer factors as $a,b$. Cancelling the positive initial count gives $ab=q$. One factor is one. $\square$

### A second route to a whole factor

The renewal test of [Addendum 228, §§6–7](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-228-what-must-a-return-renew.md#L130-L171) applies to any positive whole count in one unit. Its original application was to the background. Here we test what follows **if** the proposed multiplicity satisfies the same hypotheses.

**Theorem 240.5.** Suppose the same reduced ratio $a/b>0$ carries a fixed positive initial whole count $W_0$ through $n$ replacements, with every resulting count whole. Then $b^n$ divides $W_0$. Indefinite repetition requires $b=1$.

**Proof.** Iteration gives $b^n W_n=a^n W_0$. Coprimality removes $a^n$ from the divisibility requirement. For $b>1$ the powers eventually exceed $W_0$. $\square$

The pattern $2,3,4,6,8,12,16,\ldots$ renews a factor of two every two steps. Its individual factors are $3/2$ and $4/3$. Every count is whole.

A finite upper bound on the available whole count also excludes indefinite strict growth. Every strict increase adds at least one. An indefinitely growing pattern requires a source of further capacity. [Addendum 231, §6](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-231-when-must-the-background-increase.md#L136-L164) identifies such a source in a finite renewal example.

## 240.6. Which gravitational count is renewed?

At a fixed boundary a local return to the same macrostate in the same multiplicity landscape gives

$$
 \prod_{i=0}^{n-1}\frac{W(x_{i+1})}{W(x_i)}
 =\frac{W(x_n)}{W(x_0)}=1 .
 \qquad (240.5)
$$

This is [Part I, Theorem 11](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/canon/part-i.md#L4778-L4799). The enclosing boundary may count the completed return as one occurrence. Whether its own multiplicity changes, and by how much, depends on what it can replace together.

For the receiving comparison of 239 at a common $m$, let $N_0,N_1,N_2$ count the retained positions at three independently specified cuts. Equation (239.2) gives

$$
 \frac{W_2W_0}{W_1^2}
 =\left(1+\frac1m\right)^{N_2-2N_1+N_0}.
 \qquad (240.6)
$$

Equal successive multipliers require equal net changes in the number of positions. The $5,13,29$ example fails this test. At $m>1$ every positive increase of this form has a denominator greater than one in lowest terms. Repeating that same factor indefinitely on a finite initial whole count would violate Theorem 240.5.

### The remaining physical comparison

[Addendum 232, §11](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-232-what-must-a-fixed-area-distinguish.md#L280-L286) asks which distinctions must remain available through area. Here the question is whether a change in that area must also preserve the number of replacements.

An effective horizon multiplicity obtained from a semiclassical entropy need not be an exact integer count. [Addendum 043, §§41–42](https://github.com/r2dscience/r2d-canon-publication/blob/a42bdef8d2788c4e0bb7e25486be841d745fc530/addenda/addendum-043-horizon-multiplicity-occurs-before-planck-area-calibration.md#L1051-L1079) separates these identifications. Thus the integer argument by itself supplies no minimum physical area.

Even if completion did renew a fixed positive area increase, we would still need to ask what that increase would let us count. The gravitational horizon gives this question a particularly stringent test.

**Formal verification.** Renewal and Partitions check the finite maps, word and total counts, growth bounds, the 24 cases, prime indivisibility and whole-count renewal. The proof guide specifies the asymptotic and physical readings.
