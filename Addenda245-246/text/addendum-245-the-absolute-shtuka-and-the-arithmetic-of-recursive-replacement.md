---
r2d_id: "addendum-245"
title: "R²D Addendum 245 — The Absolute Shtuka and the Arithmetic of Recursive Replacement"
subtitle: "From the Langlands program to the multiplicity of muscle"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 245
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

A *mathematical theory of everything* would explain why seemingly unrelated branches of mathematics give exactly the same answers. The Langlands program connects the arithmetic of equations with the harmonics of functions. The proposed theory of absolute shtukas brings these descriptions together in a common geometry over the integers.

## 245.1. The anonymous Lean release

An anonymous author has posted [constantterm/gln](https://github.com/constantterm/gln), a collection of more than **18 million lines of mathematics in Lean**. Lean is a language in which a computer can check each step of a proof against precise definitions. The repository claims proofs of the following results, among others.

- Langlands reciprocity for general linear groups over number fields
- The Ramanujan and Selberg conjectures in that setting
- The grand Riemann hypothesis
- Automorphy of motives
- A construction of absolute shtukas

On December 29, [Peter Scholze wrote](https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe) that the definition Levent Alpöge had announced appeared to be in this repository. He left open how it relates to his own work. Authorship of the release remains unconfirmed.

At 15:31 UTC that day, [Andrew Sutherland at MIT](https://math.mit.edu/~drew/gln/) reported five of eight checks passed, one running and two without a verdict. Those checks concern the formal statements. Mathematicians must also examine how the definitions express the claims above.

### The finding that matters for R²D

**Multiply the scale by a prime and apply the corresponding inverse arithmetic transformation. A specified reading remains unchanged.** This is the compatibility law I examine here.

**R²D lies upstream of the shtuka.** The enclosing relation determines which changes preserve the identity of the whole, the One. I read the shtuka as an arithmetic expression of that principle. We first observed the corresponding compensation in muscle nearly thirty years ago and have been writing about it ever since.

<!-- page -->

## 245.2. The grand unification of mathematics

The [Langlands program](https://www.quantamagazine.org/what-is-maths-mysterious-langlands-program-really-about-20260909/) connects different ways of describing the same mathematical relationships. In one of its best understood examples, an arithmetic count is exactly recoverable from a Fourier coefficient.

| Discipline | Its contribution to the correspondence |
|---|---|
| Number theory | Counts solutions to an equation modulo each prime. |
| Geometry | Organizes the solutions and the transformations that preserve their relationships. |
| Harmonic analysis | Reads coefficients of a function by separating it into frequencies. |

For the [elliptic curve $y^2=x^3-x$](https://www.lmfdb.org/EllipticCurve/Q/32/a/3), the values $x=0,1,2,3,4$ give respectively one, one, two, two and one solutions for $y$ modulo five. Including the point at infinity gives eight points. For a good prime $p$, subtract the point count from $p+1$. At five we get $6-8=-2$.

Independently, the associated modular form has the Fourier expansion

$$
q-2q^5-3q^9+6q^{13}+\cdots .
$$

The coefficient at the fifth harmonic is **the same $-2$**. The correspondence holds at every prime of good reduction. One aim of unification is to explain the entire agreement by finding a common structure on which both kinds of symmetry act.

## 245.3. A shtuka identifies a structure across change

A shtuka specifies how a mathematical structure can change and still be identified with its original form. The Russian word *shtuka* means a thing or gadget. The classical example has three ingredients.

1. A family of vector spaces organized over a curve, called a vector bundle.
2. An arithmetic transformation called Frobenius.
3. An identification of the bundle with its Frobenius transform away from designated places, called *legs*, where controlled changes are allowed.

Drinfeld introduced shtukas. Laurent and Vincent Lafforgue used them to establish major parts of the Langlands correspondence for function fields.

**The extraordinary possibility is that the integers themselves admit a comparable construction.** This is the ambition behind [absolute shtukas](https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf#page=14).

<!-- page -->

## 245.4. The difficulty of bringing all primes together

In arithmetic modulo a prime $p$, the Frobenius transformation $x\mapsto x^p$ preserves addition as well as multiplication. In particular,

$$
(x+y)^p\equiv x^p+y^p\pmod p .
$$

Every intermediate coefficient in the binomial expansion is divisible by $p$. Over the integers those terms remain. Even squaring gives $(x+y)^2=x^2+2xy+y^2$.

Each prime gives a different power map on polynomials. The challenge is to make all these maps compatible in one arithmetic geometry. [Scholze dates his pursuit of this goal](https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe) to about 2014.

## 245.5. The invariant in the released Lean code

I examined [ShtukaTheory.Scaling.TheoremC](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Motives/AbelianVarieties/Shtukas/Scaling/Defs.lean#L61-L64). Fix a place $\omega$ over a good prime $p$. With the stated level, support and zero-height conditions, its central equation is

$$
\boxed{R_\omega(ps,F_\omega^{-1}\sigma)=R_\omega(s,\sigma)} .
\qquad (245.1)
$$

Here $s>0$ is the scale, $\sigma$ is a Galois label and $F_\omega$ is the Frobenius element at that place. $R_\omega$ reads the horizontal flag, a nested family of data, after reduction at depth zero. **Multiply the scale by $p$ and apply inverse Frobenius to the label. The reading stays the same.**

### The prime recurrence in Evaluation 006

Writing $t=\ln s$ makes the connection with [Evaluation 006, §7](https://github.com/r2dscience/r2d-independent-research/blob/main/evaluations/006-openai.md#L220-L244) explicit.

$$
\ln(ps)=\ln s+\ln p=t+\ln p.
$$

The rule in [OpenAI’s arithmetic cohomology](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2476-L2483) carries a finite label $g$ to $g\phi$ at an unramified place. Compare the two laws in a common finite group, using $\sigma$ for the image of the Galois label and $\phi$ for the image of Frobenius. Set $g=\sigma^{-1}$. Then

$$
(g\phi)^{-1}=\phi^{-1}\sigma .
$$

Both the displacement and the change of label agree. OpenAI’s construction also identifies the endpoints of the step. In (245.1) the scale after $j$ steps is $p^js$. The reading is preserved while the positive scale grows. Closing the orbit requires an additional identification.

<!-- page -->

## 245.6. The correspondence with R²D

[Addendum 176, *A Common Basis Across All Primes*](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-176-what-must-agree-across-all-primes.md), dated December 17 and revised December 19, describes a count in which each occurrence retains its position. Write $[a]_q=1+q+\cdots+q^{a-1}$. Grouping $ab$ positions in either order gives

$$
[ab]_q=[a]_q[b]_{q^a}=[b]_q[a]_{q^b}.
$$

Two groups of three and three groups of two record each of the six positions exactly once. Addendum 176 went further. In its normalized model, one integral change of basis works across all primes precisely when the assignments made in both orders agree for every pair of primes. The block identity above describes the positions. The condition on assignments is what lets the two groupings express the same enclosure.

| Absolute shtuka | R²D interpretation |
|---|---|
| Common arithmetic setting | An enclosing multiplicity defines which realizations belong together. |
| Prime rescaling | A count changes scale by a multiplicative factor. |
| Frobenius action | An arithmetic way of comparing realizations across replacement. |
| Invariant reading | Jointly compatible changes preserve the identity read at the boundary. |
| Local descriptions | Subordinate realizations express one enclosing relation. |

## 245.7. The ontological significance

**Arithmetic, geometry and harmonics can agree because they are different readings of the same enclosing multiplicity.** Arithmetic expresses relations among counts. Geometry expresses their organization. Harmonics express recurrence.

That is the direction of explanation in R²D. The enclosure determines which distinctions the descriptions share. We can then count those distinctions or represent them geometrically without giving either representation priority over the enclosure.

**Enclosing compatibility and recursive replacement alone do not select the absolute shtuka.** They leave open the choice of prime action, the scale, and the reading to preserve. The arithmetic construction supplies those choices. The distinction is easiest to see in the experiment from which R²D began.

<!-- page -->

## 245.8. The experimental origin of R²D

**We observed force falling while the fraction of strongly bound myosin heads remained nearly constant.** The chemistry and mechanics changed together. Measuring the molecular population alone would have missed that response.

In [1998](https://doi.org/10.1073/pnas.95.6.2944), we used electron paramagnetic resonance (EPR) to resolve two orientations of a probe on the light-chain domain of myosin in scallop muscle. The angles differed by $36^\circ\pm5^\circ$. Activation redistributed the population between those orientations. That gave us a way to measure how the population changed as force changed.

In [1999](https://doi.org/10.1016/S0006-3495(99)77100-6), we measured the spectrum and isometric force together. We changed inorganic phosphate while holding muscle length fixed. Two comparisons illustrate the result in [Table 1](https://www.cell.com/article/S0006349599771006/pdf#page=4).

| Preparation | Change in estimated strong-binding fraction | Fractional change in force |
|---|---|---|
| Scallop, light-chain probe | $+0.003\pm0.010$ | $-0.14\pm0.03$ |
| Rabbit, catalytic-domain probe | $+0.003\pm0.010$ | $-0.40\pm0.06$ |

Values are means and standard deviations. In both preparations force fell. At the resolution of the experiment we could find no corresponding redistribution large enough to account for that fall by counting identical force-bearing heads.

### The thermodynamic interpretation

Assume the actin-binding and phosphate-release step is near equilibrium, as in Eq. 2 of the 1999 paper. In molar units let $r$ include the population ratio and actin activity, $c=RT\ln a_{P_i}$ the phosphate term and $m$ the mechanical potential. At fixed temperature and standard term,

$$
r+c+m=-\Delta G^\circ,\qquad
\Delta r+\Delta c+\Delta m=0. \qquad (245.2)
$$

If the population term stays fixed, the change in mechanical potential must offset the chemical change. Within experimental resolution, the population term changed very little. Our [2000 thermodynamic model](https://doi.org/10.1023/A:1005615925390) located this balance in the motor ensemble.

When I say retrospectively that **we observed the shtuka in muscle**, I mean that we saw a change in one part of a system compensated by a change in another, preserving a relation defined for the whole. My subsequent work made the multiplicity of that whole explicit.

<!-- page -->

## 245.9. The explicit count in Langmuir

**One measured occupancy can be realized in many ways.** In [*Langmuir* (2022), p. 15909](https://doi.org/10.1021/acs.langmuir.2c01622), I counted those ways explicitly. For $N$ binary motors, let $\pi$ report the number bound, $k=N_{AM}$, leaving $N_M=N-k$ unbound. Every choice of $k$ motors is admitted. In R²D notation,

$$
W_N(k)=|\pi^{-1}(k)|=\Omega=\frac{N!}{N_M!\,(N-N_M)!}=\binom Nk.
\qquad (245.3)
$$

![All 32 binary arrangements of five motors grouped into six occupancies. The two central columns have ten arrangements each.](figures/Addenda245-246/multiplicity.png)

**Figure 245.1.** Each row of five marks is one arrangement. A filled mark identifies a bound motor. Two bound motors can be realized in ten ways. The occupancy measurement gives the same answer for all ten.

**Proposition 245.1.** For $0\le k<N$, count a binding step by choosing an initial arrangement and one of its $N-k$ available motors. Count the same comparisons backward by choosing the final arrangement and the motor just bound. Thus

$$
(N-k)W_N(k)=(k+1)W_N(k+1).
\qquad (245.4)
$$

The entropy change in *Langmuir*, before the large-number approximation, follows immediately.

$$
\Delta S=k_B\ln\frac{W_N(k+1)}{W_N(k)}
        =k_B\ln\frac{N-k}{k+1}.
\qquad (245.5)
$$

Moving from two bound motors to three changes occupancy while leaving multiplicity at ten. Moving from one to two doubles multiplicity. Both steps bind one motor. The two enclosing counts determine the entropy change.

This is how multiplicity enters force balance. For large $N_{AM}$ the term $-T\Delta S$ approaches $k_BT\ln(N_{AM}/N_M)$. In the model, even when $\Delta G^\circ=0$, a mechanical potential can balance that term.

<!-- page -->

## 245.10. The same multiplicities give the Frobenius identity

The number of arrangements with $k$ motors bound is the coefficient of $x^k$ in the binomial expansion. All the multiplicities from (245.3) occur in one polynomial.

$$
P_N(x)=\sum_{k=0}^N W_N(k)x^k=(1+x)^N .
\qquad (245.6)
$$

For five motors this is $1+5x+10x^2+10x^3+5x^4+x^5$. Rotating the five labels explains why the middle coefficients vanish modulo five. Every selection of one, two, three or four positions passes through five distinct arrangements. Select all five and every position moves while the selection stays the same. This is the comparison in [Addendum 176, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-176-what-must-agree-across-all-primes.md).

For prime $p$ every nonidentity rotation runs through the whole cycle. Only the empty and complete selections are fixed. Every other selection belongs to a family of size $p$. Reducing the coefficients modulo $p$ gives

$$
P_p(x)\equiv 1+x^p\pmod p.
\qquad (245.7)
$$

This is Frobenius in the prime field. Set $X=x^p$. The two fixed selections give $1+X$, the polynomial of one binary distinction. In *Langmuir*, ten arrangements at occupancy two enter an entropy calculation. Here the same ten contribute zero modulo five because they fall into two complete groups of five.

### A complete group can be read at the next scale

**Theorem 245.2.** Write $N=np+r$ with $0\le r<p$. Then

$$
\begin{aligned}
P_N(x)&\equiv P_n(x^p)P_r(x)\pmod p,\\
\binom{N}{jp+i}&\equiv\binom nj\binom ri\pmod p\qquad(0\le i<p).
\end{aligned}
\qquad (245.8)
$$

Raise (245.7) to the $n$th power and multiply by $P_r$. The degree of $P_r$ is less than $p$, so there is only one possible pair of contributions at degree $jp+i$. This is the one-digit step in [Lucas’ theorem](https://math.colgate.edu/~integers/w81/w81.pdf#page=1). Keeping the coefficients at multiples of $p$ and dividing their indices by $p$ gives the whole selection inventory of $n$ modulo $p$.

<!-- page -->

## 245.11. A completed group counts as One

**A change of scale needs a rule for recognizing completion.** Thirteen marks make two groups of five with three left over. The remainder is three. The coefficient $\binom{13}{5}=1287$ has remainder two. It reads the count of completed groups modulo five.

To retain the position of every occurrence write $[N]_q=1+q+\cdots+q^{N-1}$, with $[0]_q=0$. The mark with exponent zero is the first. A selection of $k+1$ positions has a unique last position. Choosing its $k$ predecessors shows that the coefficient of $x^k$ in $[N]_{1+x}$ is $\binom N{k+1}$. The shift by one matters. Selecting degrees $pj+p-1$ in this record reads $\binom N{p(j+1)}$. By (245.8) this reduces to $\binom{\lfloor N/p\rfloor}{j+1}$ modulo $p$. We recover the position record of the completed groups, coefficient by coefficient.

Let $\Phi_p f(q)=f(q^p)$. Over the integers this is substitution. Over the prime field it agrees with Frobenius. Define the [Cartier section](https://gauss.math.yale.edu/~adb68/AutomataCurves.pdf#page=12) selecting the last position of each group, with the count begun at a specified origin,

$$
\mathcal C_p\!\left(\sum_i a_iq^i\right)
=\sum_{j\ge0}a_{pj+p-1}q^j.
\qquad (245.9)
$$

**Theorem 245.3.** For every positive integer block length $p$,

$$
\boxed{\mathcal C_p\!\left([p]_q\,\Phi_p f\right)=f},
\qquad \mathcal C_p([N]_q)=[\lfloor N/p\rfloor]_q .
\qquad (245.10)
$$

Each coefficient of $f$ is repeated at all $p$ positions of its block. Extraction retains it once. Substitution alone would leave the final position empty for $p>1$. For thirteen positions grouped by five, the selected exponents are 4 and 9. They give $1+q$.

**Uniqueness.** Require a linear rule $C$ on integer polynomials to count every shorter initial block as zero, count $[p]_q$ as one, and obey $C(q^pf)=qC(f)$. Subtracting successive initial blocks fixes $C(q^i)$ to zero for $i<p-1$ and to one for $i=p-1$. The shift rule fixes every remaining monomial. Thus (245.9) is forced under these requirements.

Grouping first by $a$, then by $b$, selects exactly positions $ab,2ab,\ldots$ in ordinary numbering. Consequently $\mathcal C_b\mathcal C_a=\mathcal C_{ab}=\mathcal C_a\mathcal C_b$. This works for six just as it works for five. The enclosure specifies which groupings are permissible. Primality entered (245.7) when we required every intermediate coefficient to vanish modulo the group size. That fails for six, since $\binom62=15$.

**Frobenius changes the scale. The rule for completion says when a group counts as One.**

<!-- page -->

## 245.12. The exact scope of the correspondence

**The counting correspondence is exact.** The multiplicities in the *Langmuir* calculation are the coefficients in the Frobenius calculation. With a fixed origin and the stated rules for counting a group, the Cartier section is the unique linear reading of integer polynomials that counts each complete group once.

There is also a precise constraint on how far we can take the comparison with the absolute shtuka. Preserving a reading tells us which changes are compatible with it. Several different systems of change can preserve the same reading.

### Invariance and identification

**Proposition 245.4.** For a transformation $T$, put two descriptions in the same class if a finite sequence of forward or backward steps connects them. A reading $R$ is constant on these classes exactly when $R(Tx)=R(x)$ for every $x$.

Each step preserves the answer, hence so does every chain. Conversely, a single step is a chain. To identify the classes exactly, the reading must also distinguish different classes.

A concrete example is the distinction between an unchanged reading and an unchanged state. A fixed label and two alternating labels can both display the same constant reading. A map that matched their changes would have to send the fixed label to a label fixed by the interchange. Neither alternating label is fixed.

### The additional arithmetic data

The [released definition](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean#L30-L58) specifies how prime-power changes affect lattices and Frobenius actions. It imposes trace and size conditions. Its uniqueness clause identifies qualifying candidates through a specified generic comparison. These requirements carry mathematical content beyond the invariant in (245.1).

The muscle experiment and the scaling equation share a compensating relation. Identifying them as the same mathematical system would require a map that matches both changes and readings. Spectroscopy resolved population changes. The force transducer measured the mechanical response. Neither measurement supplied an arithmetic action on those populations.

**The contribution of R²D is to locate the common requirement before choosing its representation.** Addendum 246 develops the consequence for unification. One rule can reconcile every available reading and still leave more than one possible enclosure.

**Formal verification.** The 62 named theorems check the conditional compensation law, the selection identities, the completion rule and the distinction between invariant and identifying readings. [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda245-246/THEOREMS.md)
