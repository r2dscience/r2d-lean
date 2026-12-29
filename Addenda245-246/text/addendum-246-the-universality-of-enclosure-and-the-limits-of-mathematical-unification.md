---
r2d_id: "addendum-246"
title: "R²D Addendum 246 — The Universality of Enclosure and the Limits of Mathematical Unification"
subtitle: "What a complete set of measurements can establish"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 246
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-29"
promotion_basis: "explicit_author_authorization_2026-12-29"
date: "2026-12-29"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 29, 2026

**Status:** Author-approved for canon publication

## Abstract

**We can discover a universal principle of enclosure without discovering a universal enclosure.**

R²D begins with a rule for counting. The enclosing multiplicity determines which realizations count as the same One and which changes preserve that identity. This principle can apply at every scale. Its universality tells us neither how many scales there are nor whether one final enclosure contains them all.

## 246.1. One theory can admit many shtukas

In [Scholze’s account](https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe), *absolute* refers to the ambition of developing shtukas over the integers. The [anonymous Lean release](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L37220-L37225) makes the scope of that ambition unusually clear.

| Mathematical claim | Scope of the claim |
|---|---|
| A common setting | One arithmetic framework accommodates comparisons across primes. |
| Existence | For each eligible Galois representation, there is a [corresponding structure](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L30-L58). |
| Uniqueness | For a given representation, qualifying candidates agree under a specified comparison. |

The representation can vary. A uniqueness statement for each representation therefore allows a whole family of shtukas. The word *absolute* describes the scope of the arithmetic theory. It does not designate a single final enclosure.

### The limit on identifying a final enclosure

**An observer can establish that an enclosure is final only if the available readings distinguish it from every admissible larger alternative.** If even one larger alternative gives the same complete record, every calculation using that record gives the same answer in both cases.

R²D makes this limit precise. A measurement can determine an entire law of recurrence while leaving the size of the system that realizes it undecided. The same mathematics also tells us when a further measurement, or a known bound on the count, settles the matter.

<!-- page -->

## 246.2. The exact information a count retains

**The first 25 readings determine the remainder on division by 25.** A system with 13 positions and a system with 38 therefore give identical answers. Counting selections of 25 positions supplies the first reading that distinguishes them.

The integers in this result come from the multiplicity calculation in my [*Langmuir* paper](https://doi.org/10.1021/acs.langmuir.2c01622). With $N$ motors and $k$ bound, the number of compatible arrangements is $W_N(k)=\binom Nk$. As shown in Addendum 245, those numbers are the coefficients of $(1+x)^N$.

Here we read the coefficients in order, beginning at degree zero, and keep only each remainder after division by five. Applying Frobenius twice gives

$$
(1+x)^{38}\equiv(1+x)^{13}(1+x^{25})\pmod 5. \qquad (246.1)
$$

The additional factor first contributes at degree 25. Three coefficients show where the distinction enters.

| Selection size | 13 positions, modulo 5 | 38 positions, modulo 5 |
|---|---|---|
| 1 | 3 | 3 |
| 5 | 2 | 2 |
| 25 | 0 | 1 |

### The enclosing count that the first readings miss

Thirteen positions make two groups of five with three left over. Thirty-eight make seven groups of five with three left over. On grouping the groups by five, both leave two. Only the second count completes a group of twenty-five.

$$
13=3+2\cdot5,\qquad 38=3+2\cdot5+1\cdot25.
$$

The coefficient at degree 25 reads precisely that occurrence. Repeating measurements below that degree can never reveal it.

This is an arithmetic experiment with the coefficients. The original muscle calculation uses their integer ratios. One unreduced value, $W_N(1)=N$, would distinguish the two counts immediately. **What we can recover depends on which comparison the measurement preserves.**

<!-- page -->

## 246.3. The exact limit of a finite set of prime comparisons

**Each prime comparison repeats at a known interval.** The first common return gives the exact spacing between counts with identical records.

For a prime $p$ and depth $d\geq 0$, retain the following record, writing zeros for selections beyond $N$.

$$
A_{p,d}(N)=\left(\binom Nk\bmod p\right)_{0\leq k<p^d}.
$$

**Theorem 246.1.** Take any finite list of such comparisons. Set $L$ equal to the least common multiple of their cutoffs $p^d$, with $L=1$ for the empty list. Then

$$
\boxed{\text{All retained answers agree for }N,M
\quad\Longleftrightarrow\quad N\equiv M\pmod L.}
\qquad (246.2)
$$

**Proof.** First use one comparison. Adding $p^d$ to $N$ multiplies the selection polynomial by $1+x^{p^d}$ modulo $p$. All coefficients below the cutoff are unchanged. Conversely, by repeated use of (245.8), the coefficient at degree $p^j$ gives

$$
\binom{N}{p^j}\bmod p
=\left\lfloor N/p^j\right\rfloor\bmod p . \qquad (246.3)
$$

For $0\leq j<d$ these are exactly the first $d$ digits of $N$ in base $p$. Agreement therefore requires the same remainder modulo $p^d$. For all comparisons to agree, every cutoff must divide the difference. This is equivalent to divisibility by $L$.

### Three consequences for unification

**Without a bound.** Every finite record admits $N,N+L,N+2L,\ldots$ when there is no upper bound. Adding finitely many comparisons can enlarge the period of ambiguity. It cannot eliminate it over all natural counts.

**Exact recovery.** An independently established bound $0\leq N<L$ makes that very record conclusive. Alternatively, retaining every depth at just one prime determines $N$ uniquely, since all of its digits are then available.

**One further distinction.** Multiply $L$ by all the listed primes and add one. Any prime divisor of the result is new and cannot divide $L$. Its first digit separates $N$ from $N+L$ for every $N$. The arithmetic supplies the test. Whether a physical observer can make it depends on the enclosure.

<!-- page -->

## 246.4. Recurrence can continue without new distinctions

**Enclosing compatibility and recursive replacement allow a system to renew indefinitely while preserving exactly the same distinctions.** They do not require a new distinction at every scale.

At one boundary let the only readable answers be A and B. At every further boundary admit exactly two joint realizations. AA realizes B and BB realizes A. The rule can be applied to assemblies of arbitrary depth. Every permitted answer can be renewed, and knowing the depth and the answer recovers the earlier answer. Neither A nor B replaces itself in one step. Each returns in two. All reports together still distinguish only two cases.

Adding an independent switch would introduce a new comparison. [Part I, Axioms 3 and 4](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4439) assign the joint domain to the enclosing boundary and allow the meaning of a count to change with that boundary. Repeating that boundary rule never introduces the independent switch.

### The precise condition for continued refinement

Fix a common set of possible cases $\Omega$. Each permitted test $t$ gives an answer $F(x,t)$ on case $x$. Assume that every test has finitely many possible answers and any finite list of answers can be retained jointly. Include unavailability as an answer if it matters. A full profile is the function $t\mapsto F(x,t)$.

A **strict refinement** preserves every distinction of the old record and separates at least one pair of cases previously read as the same.

**Theorem 246.2.** Every finite record admits a strict refinement if and only if the permitted comparisons give infinitely many distinct full profiles.

**Proof.** A finite list of tests has only finitely many answer patterns. If there are infinitely many profiles, two different profiles agree on the list. Choose a test on which they differ and append it. All earlier answers remain readable.

Conversely, suppose there are only finitely many profiles. For each pair of distinct profiles choose one test separating them. Combining those finitely many tests gives a record distinguishing every pair that any allowed test could distinguish. It admits no strict refinement.

The ability to retain the answers together matters. An instrument that must erase its first answer to obtain the second need never realize the combined record. This is the issue of [Addendum 232, §§5–6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-232-what-must-a-fixed-area-distinguish.md) in a general form.

<!-- page -->

## 246.5. An exact law can leave the mechanism unidentified

**A mechanism with 60 positions and one with 420 positions produce identical readings on six dials for all time.** A seventh dial that reads the mechanism’s current position distinguishes them after 60 advances.

Both start at zero and advance one position per event. Dial $d$ reports the position modulo $d$, for $d=1,2,3,4,5,6$. The display repeats after $\operatorname{lcm}(1,2,3,4,5,6)=60$ events. This is the arithmetic of [Addendum 203, Theorem 203.5](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-203-primes-before-arithmetic-entropy.md).

![Seven different positions of the 420-position mechanism give the same six zeros. A seventh dial distinguishes them in the order 0, 4, 1, 5, 2, 6.](figures/Addenda245-246/seventh-dial.png)

**Figure 246.1.** The 420-position mechanism occupies seven different positions when the first six dials all read zero. The seventh dial distinguishes every one of them.

**Theorem 246.3.** The projection $\rho(u)=u\bmod60$ carries each advance of the 420-position mechanism to the corresponding advance of the 60-position mechanism. For every starting position $u$ and every elapsed count $t$,

$$
\rho((u+t)\bmod420)=(\rho(u)+t)\bmod60. \qquad (246.4)
$$

This follows because 60 divides 420. Each old position $v$ has exactly seven preimages, $v+60j$ with $0\le j<7$. No rule operating on the entire six-dial history can identify the mechanism in both cases.

In fact, replace 420 by any positive multiple of 60. Every predicted reading still holds. Infinitely many cyclic mechanisms fit the same complete history.

### The seventh dial measures a different quantity

After 60 advances from zero, the short mechanism is back at zero. The long one is at 60. Their current positions modulo seven are **zero and four**.

A seventh dial counting elapsed events would read four in both cases. The distinction comes from coupling the dial to the position of the mechanism.

<!-- page -->

## 246.6. The criterion for knowing an enclosure is final

**The existence of a final enclosure and our ability to identify one are separate mathematical claims.** An enclosure is maximal if no admitted enclosure strictly extends it. If we proved that every enclosure admitted a strict extension, we would have proved that none was maximal. Recursive replacement alone leaves both possibilities open.

Even when no fixed finite inquiry covers all cases, an individual case may be knowable. For example, testing an unknown natural number for equality to $0,1,2,\ldots$ identifies each particular number in finitely many steps. Every fixed finite list still misses infinitely many numbers.

### A complete record must distinguish opposing verdicts

Let $R(e)$ contain the complete accessible record in case $e$, including every retained reference. Let $D(e)$ be the answer sought, such as whether the observed boundary is terminal. Recall the recovery criterion of [Addendum 233, Theorem 233.2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-233-mathematics-before-occupancy.md).

$$
\begin{aligned}
&\exists f\ \forall e,\quad f(R(e))=D(e)\\
&\quad\Longleftrightarrow\quad
\forall e,e',\quad R(e)=R(e')\ \Longrightarrow\ D(e)=D(e').
\end{aligned}
\qquad (246.5)
$$

In words, **a record determines the answer exactly when all cases giving that record agree on the answer.** A rule using the record must give the same answer each time. Conversely, if the cases agree, we can assign that common answer to the record. The criterion says nothing about how much work it takes to find it.

### Two enclosures can give the same complete report

For each report $x$, admit a terminal case reporting $x$ and a larger case carrying $(x,b)$ with either value of a hidden binary distinction $b$. The internal report in the larger case is still $x$. Every report now admits opposed verdicts. Appending any calculation of $x$ preserves the ambiguity. An additional test settles finality exactly when, for each $x$, it separates the terminal case from both larger cases.

The limit is exact for this observer. To conclude that finality is unknowable to every observer, we would need to establish that such opposed cases remain possible at every relevant boundary.

<!-- page -->

## 246.7. The scientific significance of enclosure

**R²D organizes science according to what a system must preserve as it changes.** The enclosing relation defines what counts as the same occurrence. It determines which subordinate differences may disappear and which must remain readable.

This is the thread connecting the absolute shtuka, the arithmetic of multiplicity and our original measurements in muscle.

| Comparison | The distinction it preserves |
|---|---|
| The scaling law in Addendum 245 | The reduced reading stays fixed when scale and arithmetic label change together. |
| The prime comparisons | All the retained coefficients together identify the count modulo a precisely determined period. |
| The muscle ensemble | Opposing chemical and mechanical changes can preserve the population term in the near-equilibrium balance. |

### The contribution of the force transducer

In [1999](https://doi.org/10.1016/S0006-3495(99)77100-6) we recorded the molecular spectrum and isometric force on the same preparation. When phosphate changed, the estimated strongly bound fraction changed by only 0.003 in each of the two comparisons in Addendum 245. Force fell by 14 percent in one preparation and 40 percent in the other.

We could have refined our estimate of the population by repeating the spectrum. The force transducer gave us a different comparison. It revealed the mechanical response that the population reading alone had failed to resolve.

The [*Langmuir* calculation](https://doi.org/10.1021/acs.langmuir.2c01622) made the enclosing count explicit. Ten different arrangements of five motors realize the occupancy “two bound.” This is the starting point of R²D. The ensemble defines what counts as One. The arrangements tell us how many ways that One can be realized.

### The limit of mathematical unification

The accompanying Lean proofs establish when comparisons determine a count, when a further comparison can reveal a distinction and when the whole accessible record fails to decide a claim. This gives the R²D interpretation a specific scientific consequence.

**A law can be complete for every comparison we have made. Establishing that we have made every comparison nature permits is a different scientific achievement.**

**Formal verification.** The 63 named theorems check finite prime comparisons, strict refinements, the two mechanisms and the criterion for determining a verdict from the available record. [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/THEOREMS.md)
