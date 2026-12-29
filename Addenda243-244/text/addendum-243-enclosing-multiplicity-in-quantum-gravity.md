---
r2d_id: "addendum-243"
title: "R²D Addendum 243 — Enclosing Multiplicity in Quantum Gravity"
subtitle: "What Witten’s spectrum fixes and Feynman’s interference reveals"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 243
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

**A quantum theory of gravity can tell us exactly how many states belong to one level and still leave open what counts as one gravitational return.** In Edward Witten’s example, two theories agree on the number of states at every positive level. They disagree on how many begin a new family. Even a count of all primitive cycles constructed from those levels cannot distinguish the two theories. Richard Feynman gives us a different way to ask what an observer can recover. We apply his interference rule to the same levels and identify the additional measurement that would put a quantum description in conflict with a gravitational readability horizon.

## 243.1. The 196,884 states

Suppose an observer learns that one level contains 196,884 independent states. How many are new at that level?

[In R²D the One is the identity preserved across replacements](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-233-mathematics-before-occupancy.md#L39-L66). Here the first One is the specified level. Asking which states start a new family adds a second condition. A quantum theory can contain states obtained by acting on states at lower levels. In the conformal field theory considered here, a *primary* starts a family. Its *descendants* belong to that family. Counting the states at one level does not tell us how many families start there.

In [*Three-Dimensional Gravity Revisited*, §3](https://arxiv.org/pdf/0706.3359#page=30), Witten proposes a description of pure gravity in a spacetime with two spatial dimensions and a negative cosmological constant. We consider the holomorphic sector of the proposed boundary theory at $k=1$. Its central charge is 24. A field of conformal weight $h$ contributes at shifted level $n=h-1$. Thus the vacuum has level $-1$, and weight two gives the first positive level.

Write $Z(q)=\sum_n W_n q^n$. The power identifies a level. Its coefficient gives the dimension of that level’s state space, the number of independent directions in any basis. Even two independent states admit infinitely many superpositions.

For this model Witten imposes a condition on the **whole spectrum**. Descriptions obtained by changing the choice of cycles on the boundary torus must give the same partition function. This is modular invariance. The allowed singularities and the prescribed vacuum terms matter too. Together they fix the positive counts before we name any of the 196,884 states.

<!-- page -->

## 243.2. The distinction at level zero

Normalize the modular function $j$ by removing its constant term. Its expansion begins

$$
J(q)=j(q)-744=q^{-1}+196884q+21493760q^2+\cdots .
\qquad (243.1)
$$

**Proposition 243.1 (The global constraint).** Assume full modular invariance, holomorphy in the upper half-plane and expansion $Z(q)=q^{-1}+s+O(q)$ at the cusp. Then $Z=J+s$.

**Proof.** The difference $Z-J$ has no pole, including at the cusp. It gives a holomorphic function on the compactified modular curve and is therefore constant. Its value at the cusp is $s$. This is the $k=1$ case of the argument in [Witten, equations (3.4)–(3.8)](https://arxiv.org/pdf/0706.3359#page=31).

The vacuum family has no state at weight one. Witten’s requirement that only the vacuum family contribute through level zero therefore fixes $s=0$. Even a change of one in the coefficient 196,884 would violate the stated conditions.

Now relax just the requirement at zero. Each weight-one state is then a primary, so $s$ counts the families that begin there. Witten compares the following theories in [“The FLM Construction”](https://arxiv.org/pdf/0706.3359#page=36). The first is the Frenkel–Lepowsky–Meurman construction. The second is the lattice theory from which they started.

| Theory | Weight-one primaries $s$ | All weight-two states | Weight-two primaries |
|---|---:|---:|---:|
| Monster | 0 | 196,884 | 196,883 |
| Leech lattice | 24 | 196,884 | 196,859 |

One weight-two state is the stress tensor, a descendant of the vacuum. Each of the $s$ weight-one primaries supplies one further descendant. The count of new families is therefore $196883-s$. Only the first row satisfies Witten’s vacuum requirement for this gravity proposal.

**Adding 24 families at weight one reduces the number that begin at weight two by 24. The size of the level stays fixed.** Every positive coefficient remains the same. The calculation is Witten’s. R²D asks which distinctions survive when we replace the spectrum by a count of compatible cycles.

In [§3, p. 32](https://arxiv.org/pdf/0706.3359#page=33), Witten associates the 196,883 primaries, paired with suitable states in the other sector, with black-hole creation. He compares $\ln(196883)\simeq12.19$ with the semiclassical value $4\pi\simeq12.57$ for one sector. The integer is exact. The entropy comparison at this level is approximate.

<!-- page -->

## 243.3. Counting the same multiplicity two ways

Take the positive coefficients $W_1,W_2,\ldots$ in (243.1). For each pair of positive integers $(i,j)$ admit $W_{i+j-1}$ distinct labels. A passage carries one such label and adds $(i,j)$ to two running counts. Allow arbitrary concatenations. At a completed cycle, forget where the reading began. Count a cycle as *primitive* if it is not a repetition of a shorter cycle. Denote the number at totals $(m,n)$ by $P_{m,n}$.

### The first comparison that can distinguish two passages

At $(1,4)$ only one passage fits. There are $W_4$ choices. At $(2,2)$ one passage gives $W_3$ choices. Two passages must each carry $(1,1)$. Repeating the same label gives a nonprimitive cycle. The two orders of two different labels give one cycle. Consequently,

$$
P_{2,2}=864299970+\binom{196884}{2}
       =20245856256=P_{1,4}.
\qquad (243.2)
$$

Every cycle at $(1,4)$ has length one. At $(2,2)$ more than nineteen billion have length two. No pairing between these sets can preserve the number of passages.

**Theorem 243.2 (The positive cycle counts).** For the specified labels and free concatenation, $P_{m,n}=W_{mn}$ for every $m,n\ge1$.

**Proof.** Put $A(x,y)=\sum_{i,j\ge1}W_{i+j-1}x^iy^j$. In $\sum_{r\ge1}A^r/r$, a primitive cycle of length $\ell$ repeated $d$ times has $\ell$ distinct starting words of length $d\ell$. Its total weight is $1/d$. Grouping words by primitive cycle and exponentiating the resulting logarithmic identity gives

$$
1-A(x,y)=\prod_{m,n\ge1}(1-x^my^n)^{P_{m,n}} .
\qquad (243.3)
$$

The [denominator identity of Borcherds, in Kang and Kim, (4.7)–(4.9)](https://www.math.snu.ac.kr/~mhkim/thesis/thesis_19.pdf#page=31), gives the same product with exponents $W_{mn}$. Each exponent is determined by its coefficient after factors of lower total degree have been removed. All comparisons are finite in any fixed degree. This proves the assertion.

**Corollary 243.2.1.** The entire positive cycle table leaves $s$ unresolved. Both rows of §243.2 give the same labels and hence the same counts. Conversely, $P_{1,n}=W_n$ recovers every positive coefficient. The missing distinction is exactly the constant term within this family. A primitive cycle counts a word up to rotation. A primary starts a family. Even the complete positive cycle table cannot tell us whether 196,883 or 196,859 families begin at weight two.

<!-- page -->

## 243.4. Feynman’s gravitational experiment

In [his 1957 Chapel Hill argument](https://www.edition-open-sources.org/sources/5/30/index.html), Feynman lets a spin measurement move a small ball to one of two positions. Its gravitational field can move a second ball. Suppose the amplification preserves coherence and the alternatives can be recombined. If gravity is described by a field, Feynman argues that the field alternatives must enter the calculation with amplitudes.

Feynman used alternatives in two distinct ways. In [his discussion of entropy](https://www.feynmanlectures.caltech.edu/I_46.html#Ch46-S5), he holds the outside description fixed and counts possible internal arrangements. In [his rules for interference](https://www.feynmanlectures.caltech.edu/III_01.html#Ch1-S7), he fixes the preparation and final detection event and adds amplitudes for indistinguishable alternatives. The second operation retains a distinction a count leaves out.

For example, let two coherent contributions to one detector be $1/2$ and $e^{i\phi}/2$. Then

$$
p=\left|\frac{1+e^{i\phi}}2\right|^2
=\frac{1+\cos\phi}{2}.
\qquad (243.4)
$$

With the same two alternatives the detector can be certain to respond or certain to remain silent. If the two routes leave perfectly distinguishable records and we ignore the records, the probability is $1/2$. Recording the route changes which alternatives can contribute coherently to the same outcome. [Addenda 101](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-101-the-enclosing-relation-before-quantum-representation.md#L153-L203) and [102](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-102-particles-are-imagined.md#L297-L333) treat the phase as a representation of a recurrence and the paths as possible histories of an enclosing transition.

### Applying Feynman’s rule to Witten’s levels

Let $H$ be the dimensionless generator with integer eigenvalues $n$ in the chosen sector. On the subspace of level $n$, the trace of evolution is $W_ne^{-int}$. For a single normalized eigenstate $|u\rangle$ there, the return amplitude is $e^{-int}$. Its return probability is one at **every** time.

Now suppose a coherent superposition of normalized states $|u\rangle,|v\rangle$ at levels 1 and 2 can be prepared and tested against itself. For $\psi=(|u\rangle+|v\rangle)/\sqrt2$,

$$
|\langle\psi|e^{-itH}|\psi\rangle|^2
=\left|\frac{e^{-it}+e^{-2it}}2\right|^2
=\frac{1+\cos t}{2}.
\qquad (243.5)
$$

The level dimensions have dropped out. This ideal comparison reads the relative phase through its cosine. Both theories of §243.2 pass the same test. This is a calculation with the proposed spectrum. Implementing it outside a black hole would require access to the preparation and measurement.

<!-- page -->

## 243.5. The return an outside observer would have to recover

[Witten explicitly describes periodic evolution](https://arxiv.org/pdf/0706.3359#page=38) in this special model. Integer levels give $e^{-2\pi iH}=I$. The question for R²D is whether one period on that clock is one completed gravitational replacement.

An energy eigenstate supplies no tick through its return probability. The two-level preparation of (243.5) does. Even there, an endpoint reading of one is compatible with any whole number of periods. Grant the observer more. Let the observer track the intervening oscillations and count $M$ full periods.

**Proposition 243.3 (When the quantum clock counts gravity).** Fix a common interval with $L>0$ completed local closures, $M>0$ observed periods and $N$ directed gravitational occurrences. A quantity is readable if it agrees across histories with identical complete exterior records $Q$. Suppose $Q$ determines $M$ and $L$. Then the gravitational recurrence $\rho=N/L$ is readable exactly when the number of gravitational occurrences per observed period, $b=N/M$, is readable.

**Proof.** The change of reference requires only the known ratio $M/L$.

$$
\rho=b\,\frac{M}{L},\qquad b=\rho\,\frac{L}{M}.
\qquad (243.6)
$$

Equality of complete records forces equality of either quantity whenever it forces equality of the other.

For example, suppose four local closures accompany two measured periods. If each period completes one gravitational occurrence, $\rho=1/2$. If each completes two, $\rho=1$. These are alternative calibrations of the same clock record. Establishing that both could occur with the **same complete exterior record** in a gravity theory would require a separate physical argument.

### The R²D conclusion

**A gravitational horizon excludes an exterior quantum clock calibrated to count the concealed gravitational recurrence against a readable local clock.** One return per period would already violate that requirement. The same is true for any known positive number per period.

[Addenda 239](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-239-continuous-gravitational-geometry-from-discrete-multiplicity.md) and [240](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-240-the-distinction-that-gravitational-quantization-must-preserve.md) examine what a discrete change preserves. [Addendum 241](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md#L97-L116) tests a fixed area increment. [Addendum 242](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md#L65-L91) tests two energy spacings. Here an observer can have an exact spectrum and a measurable period. Neither Witten’s state count nor Feynman’s interference criterion identifies a period with a completed gravitational replacement. A claim that the horizon in Witten’s proposal enforces the loss would also need the full exterior measurements. The partition function alone settles neither claim.

<!-- page -->

## 243.6. Quantum gravity among the enclosure theorems

In this comparison an enclosure theorem identifies what must be preserved when one realization replaces another. Some fix a number of alternatives. Others fix a relation every admissible realization must satisfy. The common question is which distinctions the whole requires us to keep.

| Enclosing comparison | What all compatible realizations must preserve |
|---|---|
| [Kepler · Complete orbit](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-040-keplerian-closure-occurs-before-gravitational-force.md) | At fixed total mass in the Newtonian two-body problem, $T^2/a^3=4\pi^2/(GM)$. Eccentricity can change while that ratio holds. |
| [Schwarzschild · Circular orbit](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-042-gravitational-retention-occurs-before-schwarzschild-geometry.md) | In the Schwarzschild exterior, circular geodesics preserve $\Omega^2r^3=GM$ in areal radius and time normalized at infinity. This constrains the metric’s time component. |
| [Carnot · Reversible engine](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/introduction/we-got-counting-backward.md#L51-L55) | For two fixed reservoir temperatures, every reversible engine has $\eta=1-T_c/T_h$. The working substance can change. |
| [Boltzmann · Distribution](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-177-what-did-boltzmann-count.md#L29-L55) | A specified distribution fixes the class of molecular arrangements and its size $W$. Exchanging labels within that class preserves the distribution. |
| [Bohr · Bound atom](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-159-bound-closure-compatibility-occurs-before-physical-coupling.md#L401-L427) | Ideal hydrogen has the Bohr scale $a_n=a_0n^2$. The [orbital count](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-148-bound-closure-across-gravitational-and-quantum-reads.md#L790-L809) in the quantum Coulomb problem is also $n^2$ without spin. One number sets a length ratio, the other a dimension. |
| [A. V. Hill · Muscle](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md) | Under Hill’s experimental conditions, force and shortening velocity obey $(F+a)(v+b)=(F_0+a)b$. The muscle relation constrains proposed motor cycles. |
| [Feynman · Interference](https://www.edition-open-sources.org/sources/5/30/index.html) | Alternative descriptions of the same experiment must preserve the interference probabilities. The number of paths alone leaves the relative phase open. |
| [Witten · Spectrum](https://arxiv.org/pdf/0706.3359#page=31) | In the proposed $k=1$ sector, global modular and vacuum conditions fix every level dimension. A change of basis leaves it invariant. |

### What R²D contributes

The modular constraint belongs to the conformal theory. Feynman supplies the amplitude rule. The identity for $J$ supplies the cycle counts. Enclosing compatibility and recursive replacement alone have yet to select those inputs.

R²D gives the enclosing relation organizing priority. **The One defines what counts as an alternative, which changes preserve its identity and what completes one replacement.** In the spectrum, the whole fixes a multiplicity. In the experiment, the whole fixes which alternatives can interfere. At the horizon, the decisive distinction is which completions the observer can count.

As in [Addendum 109](https://github.com/r2dscience/r2d-canon-publication/blob/1665795077e7f4c7c4d4bc11a516926e85a5fd98/addenda/addendum-109-charge-classification-occurs-before-causal-strings.md#L110-L166), identifying a quantum dimension with the number of physical horizon realizations requires a physical correspondence. A basis, a primitive cycle and a gravitational occurrence each have a counting rule. Their equivalence would be a further result.

**Formal verification.** The Lean proofs check the coefficient comparison under the modular and cycle hypotheses, the primary counts, the phase identities and the clock criterion. The proof guide distinguishes the analytic inputs from the counting arguments and the proposed physical interpretation. [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda243-244/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda243-244/THEOREMS.md)
