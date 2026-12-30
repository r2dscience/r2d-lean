---
r2d_id: "addendum-247"
title: "R²D Addendum 247 — Arithmetic Reciprocity and the Compatibility of Addition and Multiplication"
subtitle: "When a finite record of multiplicity determines an arithmetic character"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 247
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

**Status** Author-approved for canon publication

## Abstract

**A count of arrangements can give the exact value of a harmonic.** Count the ways one motor can be bound and the ways two can be bound. Retain only whether each count is even or odd. Together those two distinctions determine a sine wave at every integer and the arithmetic action of every odd prime on the fourth roots of unity.

This is the simplest setting of Langlands reciprocity. We extend the counting argument to all finite-order rank-one characters over the rationals. The result identifies precisely when a multiplicative reading can be recovered from a fixed finite set of the multiplicity comparisons in Addendum 246. It also explains how every finite sample of primes can agree with a genuine character while the complete set of primes rules out every character.

## 247.1. A harmonic in the count of arrangements

In my [*Langmuir* paper (2022), p. 15909](https://doi.org/10.1021/acs.langmuir.2c01622), the multiplicity of an occupancy with $k$ of $n$ binary motors bound is $W_n(k)=\binom nk$ when every choice of the $k$ motors is admitted. The occupancy defines what counts as the same One. The multiplicity counts its compatible realizations.

Take five motors. One bound motor can be realized in five ways. Two bound motors can be realized in ten. The first count is odd and the second is even. Now repeat those two counts for six, seven and eight motors.

| Motors $n$ | One bound $W_n(1)$ | Two bound $W_n(2)$ | Reading |
|---:|---:|---:|---:|
| 5 | 5 | 10 | $+1$ |
| 6 | 6 | 15 | $0$ |
| 7 | 7 | 21 | $-1$ |
| 8 | 8 | 28 | $0$ |

An even first count gives zero. An odd first count gives a sign, positive for an even second count and negative for an odd one. For every nonnegative integer $n$,

$$
\boxed{\big(W_n(1)\bmod 2\big)(-1)^{W_n(2)}
=\sin\left(\frac{\pi n}{2}\right)=\chi_4(n).}
\qquad (247.1)
$$

![The signs at whole motor counts follow the four-position cycle 0, +1, 0, −1 across three repetitions.](figures/Addendum247/selection-harmonic.png)

Here $n$ counts available motors. The harmonic describes how the reading changes with that count. No oscillation of a muscle in time is assumed.

<!-- page -->

## 247.2. The four distinctions behind three answers

**The same zero occurs in two different places.** At six motors the next reading is negative. At eight the next reading is positive. A record that reports only zero loses a distinction needed to count forward.

The two multiplicities retain it. The first parity gives the last binary digit of $n$. The second gives the next digit, since

$$
\binom n1\bmod 2=n\bmod 2,\qquad
\binom n2\bmod 2=\left\lfloor\frac n2\right\rfloor\bmod 2.
$$

The second identity follows by writing $n=2q$ or $2q+1$. In both cases $\binom n2$ is $q$ times an odd integer. The two parities therefore specify the position in a four-place cycle.

| $n\bmod 4$ | Parities of singles and pairs | $i^n$ | Now | Next |
|---:|:---:|:---:|---:|---:|
| 0 | even, even | $1$ | $0$ | $+1$ |
| 1 | odd, even | $i$ | $+1$ | $0$ |
| 2 | even, odd | $-1$ | $0$ | $-1$ |
| 3 | odd, odd | $-i$ | $-1$ | $0$ |

The imaginary part of $i^n$ is $\sin(\pi n/2)$. This proves (247.1). The last two columns together distinguish all four positions.

### Addition advances the count. Multiplication acts on the cycle.

Adding one advances one position. Multiplying the count by three sends position 1 to 3 and position 3 to 1. Applying that multiplication twice restores the entire cycle because $3^2\equiv1\pmod4$.

On odd counts, multiplication either preserves or reverses the sign. If either factor is even, the product is even. Hence for all positive $a,b$,

$$
\chi_4(ab)=\chi_4(a)\chi_4(b).
$$

For an odd prime $p$, arithmetic Frobenius on the field $\mathbb Q(i)$ sends $i$ to $i^p$. It fixes $i$ at primes congruent to 1 modulo 4 and sends it to $-i$ at primes congruent to 3. Thus

$$
\operatorname{Frob}_p(i)=\chi_4(p)i.
\qquad (247.2)
$$

Here the sign read from the two multiplicities tells us which arithmetic transformation occurs. This is a concrete instance of [cyclotomic reciprocity](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2).

### Two descriptions of the same distinctions

[Addendum 217](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-217-what-must-different-intelligences-agree-upon.md) gives the general principle. If $A(x)=A(y)$ exactly when $B(x)=B(y)$, the assignment $A(x)\mapsto B(x)$ is well defined and invertible on the values actually attained. Every replacement that respects this classification gives corresponding changes in the two descriptions. Here, on odd counts, the images of $i$ and the two signs distinguish precisely the same cases.

<!-- page -->

## 247.3. The exact finite recurrence criterion

[Addendum 171](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-171-what-counts-as-one-replacement.md) distinguishes replacement from an occurrence. [Addendum 172](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-172-what-does-multiplication-preserve.md) identifies what a common conversion must preserve across counts. Here we give those operations a specific arithmetic representation.

Let $F$ be a complex-valued reading of positive integers. Require

$$
F(1)=1,\qquad F(ab)=F(a)F(b)\quad\text{for all }a,b\ge1.
\qquad (247.3)
$$

The second equality includes factors that have primes in common. This is complete multiplicativity. It is an assumption of the arithmetic model. A reading can satisfy it without taking only finitely many values.

Call $P_n$ the **continuation** from $n$. It gives the present answer and every answer obtained by advancing the count one occurrence at a time.

$$
P_n=\big(F(n),F(n+1),F(n+2),\ldots\big).
\qquad (247.4)
$$

A finite enclosure that predicts this sequence must distinguish any two starts with different continuations. Conversely, if only finitely many continuations occur, they themselves serve as states. Read the first entry and advance by deleting that entry.

**Theorem 247.1.** Suppose (247.3) holds and $F(b)\ne0$ for at least one $b>1$. The following statements are equivalent.

1. There are finitely many distinct continuations $P_n$.
2. One finite cycle determines $F(n)$ for every positive $n$.
3. $F$ is a Dirichlet character of some positive modulus.
4. One finite set of the prime comparisons in Addendum 246 determines every $F(n)$.

When these conditions hold, let $M$ be the least positive period. Then

$$
\boxed{P_n=P_m\quad\Longleftrightarrow\quad n\equiv m\pmod M.}
\qquad (247.5)
$$

The least enclosure that predicts the whole continuation has exactly $M$ distinguishable positions. Its size can exceed the number of different answers it reports.

### Why the nonzero condition matters

The reading $1,0,0,0,\ldots$ satisfies (247.3) and has two continuations. The first entry never returns. This is the only normalized case excluded by the condition on $b$. The equivalence of statements 2, 3 and 4 holds even without that condition.

<!-- page -->

## 247.4. Multiplication makes a late return valid from the beginning

**Proof of Theorem 247.1.** If the continuations are finite in number, two starts $i<j$ share a continuation. Put $d=j-i$. Then

$$
F(n+d)=F(n)\qquad\text{for every }n\ge i.
$$

This leaves a possible exception before $i$. Complete multiplicativity removes it.

Fix any positive $n$. Choose a power $a=b^k$ so large that $an\ge i$. Its reading $F(a)=F(b)^k$ is nonzero. The counts $an$ and $a(n+d)$ are separated by $a$ full returns of length $d$. Consequently,

$$
F(a)F(n+d)=F(a(n+d))=F(an)=F(a)F(n).
$$

Cancel $F(a)$. The return holds at $n$, however early that position was. A finite cycle also gives finitely many continuations, so statements 1 and 2 are equivalent.

### The least cycle determines the exceptional primes

Let $M$ be the least positive period. For any $n$ with $F(n)\ne0$, put $g=\gcd(n,M)$. Advancing $k$ by $M/g$ advances $nk$ by $(n/g)M$. Therefore

$$
F(n)F(k+M/g)=F(n)F(k).
$$

Cancellation would make $M/g$ a period. Minimality forces $g=1$.

Conversely, if $\gcd(n,M)=1$, there is a positive $u$ with $un\equiv1\pmod M$. Thus $F(u)F(n)=F(1)=1$. We have proved

$$
\boxed{F(n)\ne0\quad\Longleftrightarrow\quad\gcd(n,M)=1.}
\qquad (247.6)
$$

The nonzero readings form a character on the invertible residues modulo $M$. All other residues give zero. This is the [definition of a Dirichlet character](https://dlmf.nist.gov/27.8). We include the constant character of modulus 1. Every such character is periodic. This proves the equivalence with statement 3.

If $P_n=P_m$ with $n<m$, the difference $m-n$ is a period from $n$ onward. Moving any earlier start forward by a multiple of $M$ shows that the difference works everywhere. Dividing any period by $M$ leaves a remainder that would itself be a smaller period if positive. Hence $M$ divides $m-n$. The converse follows by periodicity. This proves (247.5).

If no reading ever vanishes, take $n=M$ in (247.6). Then $M=1$, so the only possible finite cycle gives the constant reading $+1$.

The periodic character result is classical. See [Binder, Theorem 3.5](https://www.math.uchicago.edu/~may/VIGRE/VIGRE2008/REUPapers/Binder.pdf#page=6). The remaining step identifies exactly which records of multiplicity realize the cycle.

<!-- page -->

## 247.5. Which multiplicities suffice

**Theorem 247.2.** Suppose a reading has least positive period $M$. For a finite collection of prime comparisons, let $L$ be the least common multiple of their cutoffs. The collection determines every reading exactly when

$$
\boxed{M\mid L.}
\qquad (247.7)
$$

A collection with $L=M$ always exists. Its records distinguish exactly the different continuations.

**Proof.** Recall the comparison introduced in [Addendum 246, Theorem 246.1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-246-the-universality-of-enclosure-and-the-limits-of-mathematical-unification.md). For a prime $p$ and depth $d$, retain

$$
A_{p,d}(n)=\left(\binom nk\bmod p\right)_{0\le k<p^d}.
$$

Its cutoff is $p^d$. In particular, the selection counts at $k=1,p,\ldots,p^{d-1}$ supply the first $d$ base-$p$ digits of $n$. Two counts give identical records for the entire collection exactly when they agree modulo $L$. The empty collection has $L=1$.

If the record determines the reading, then $F(n+L)=F(n)$ for all positive $n$. The least period $M$ divides $L$. Conversely, if $M$ divides $L$, equal records force equality modulo $M$ and hence the same reading.

Choose one cutoff for each full prime power in the factorization of $M$. Their least common multiple is $M$. Equation (247.5) now identifies equality of these records with equality of complete continuations. This proves Theorem 247.2 and completes Theorem 247.1. $\square$

### The role of the enclosure

For a cycle of length twelve, cutoffs four and three suffice. Cutoffs two and three return together after six positions. They necessarily miss a distinction in any reading whose least period is twelve. Increasing the depth at two resolves it.

The four-position example requires only the two binary digits supplied by the single and pair counts. The count of pairs is essential. Counting singles modulo two indefinitely would never distinguish six from eight.

**The enclosure determines which multiplicities must remain distinguishable.** Once those distinctions are specified, the same record determines the reading now, after any number of added occurrences, and after multiplication by any positive integer. Both operations respect equality modulo $M$.

<!-- page -->

## 247.6. Two answers can require infinitely many distinctions

Extend the two-answer example of [Addendum 246, §246.4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-246-the-universality-of-enclosure-and-the-limits-of-mathematical-unification.md) to every prime. At a prime boundary $p$, admit two joint realizations. A complete group of $p$ copies of A realizes B. A complete group of $p$ copies of B realizes A.

Every prime replacement reverses the reading. Two reversals restore it. For a complete group of size $n$, write $\Omega(n)$ for the number of prime factors counted with repetition. The sign of the replacement is the Liouville function

$$
\lambda(n)=(-1)^{\Omega(n)}.
$$

For twelve, the groupings $2\times2\times3$ and $3\times2\times2$ both give three reversals. Every ordering and grouping agrees because $\Omega(ab)=\Omega(a)+\Omega(b)$.

There is even a preserved reading under a compensating change, as in the comparison with the absolute shtuka in [Addendum 245, §245.5](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-245-the-absolute-shtuka-and-the-arithmetic-of-recursive-replacement.md). Put $R(n,s)=s\lambda(n)$ for an orientation $s=\pm1$. For every prime $p$,

$$
R(pn,-s)=R(n,s).
$$

This example isolates the invariant. A shtuka carries additional arithmetic structure.

### What the next occurrence reveals

At two and three the sign is negative. Multiplying both counts by the same positive integer will always give equal signs. Adding one to each count gives three and four. The first sign stays negative and the second turns positive. The distinction emerges in one step.

**Proposition 247.3.** The prime reversal rule has exactly two continuations under multiplication. Under addition every distinct positive starting count has a different continuation.

**Proof.** All future products satisfy $\lambda(nk)=\lambda(n)\lambda(k)$. The present sign predicts every one of those answers, and both signs occur.

Suppose instead that two distinct starts share their additive continuation. Their positive difference $d$ gives a period after the earlier start. Take a multiple $a$ of $d$ beyond that start. Then $a$ and $2a$ are separated by a whole number of periods, so $\lambda(2a)=\lambda(a)$. Yet doubling is a prime replacement and therefore reverses the sign. This is impossible. $\square$

**A two-answer enclosure is complete for every further multiplication and insufficient for counting forward by ones.** This is why complete freedom to regroup one product cannot by itself establish arithmetic reciprocity.

<!-- page -->

## 247.7. Every finite sample can agree

**Theorem 247.4.** For every finite set of primes there is a quadratic Dirichlet character that agrees with the prime reversal rule at all sampled primes. No single Dirichlet character agrees at every prime, even after any fixed finite set of exceptions is removed.

A character of modulus 53 gives a small example. It assigns $+1$ to nonzero squares modulo 53 and $-1$ to nonsquares. Multiples of 53 give zero.

| Prime $p$ | 2 | 3 | 5 | 7 |
|:---|---:|---:|---:|---:|
| Prime reversal $\lambda(p)$ | $-1$ | $-1$ | $-1$ | $-1$ |
| Quadratic character $\chi_{53}(p)$ | $-1$ | $-1$ | $-1$ | $+1$ |

The agreement extends to every product and every power of 2, 3 and 5. Seven distinguishes the two rules because $22^2=9(53)+7$. Including seven in the original test would simply have required another character.

**Proof of finite agreement.** At each sampled odd prime $p$, choose a nonzero residue that is not a square. Such a residue exists because $x$ and $-x$ have the same square. The Chinese remainder theorem supplies a positive $D$ with all these residues and $D\equiv5\pmod8$.

Use the [Jacobi character](https://people.mpim-bonn.mpg.de/zagier/files/tex/UtrechtLectures/UtBook.pdf#page=61) $\chi_D(n)=\left(\frac nD\right)$. Since $D\equiv1\pmod4$, quadratic reciprocity gives $\chi_D(p)=\left(\frac Dp\right)=-1$ at each selected odd prime. The supplementary law at two gives $\chi_D(2)=-1$.

**Proof of global failure.** Let $B$ be the product of the excluded primes, or 1 if there are none. For any proposed modulus $M$, there exists a [prime congruent to one](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/NumberTheory/PrimesCongruentOne.lean) modulo $BM$. This prime lies outside the exceptions. Every character modulo $M$ takes value $+1$ there. Prime reversal gives $-1$. $\square$

### One bound changes the result

For any proposed upper bound $K$ on the modulus, choose a prime congruent to 1 modulo $B\,K!$. **That one prime rules out every character of every modulus up to $K$.**

Take $K=5$ with no excluded primes. Since $5!=120$, the prime $241=1+2(120)$ returns to the position of 1 for every modulus from 1 through 5. All those characters give $+1$ at 241. The prime reversal rule gives $-1$.

More generally, fix a domain of tests. If every finite sample can be matched with one common bound on the modulus, a global match exists. There are only finitely many characters within the bound. If each failed somewhere, one failed test per character would give a finite sample defeating them all. The converse follows by using the global character on every sample.

<!-- page -->

## 247.8. The correspondence with Langlands

[Addendum 245](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-245-the-absolute-shtuka-and-the-arithmetic-of-recursive-replacement.md) began with the agreement between arithmetic and harmonic descriptions. We can now exhibit one enclosing count that determines both descriptions in finite-order rank one over the rationals.

Let $M$ be the least period in Theorem 247.1 and let $\zeta_M$ be a primitive $M$th root of unity. The automorphisms of $\mathbb Q(\zeta_M)$ are indexed by invertible residues $a$ modulo $M$. They satisfy

$$
\sigma_a(\zeta_M)=\zeta_M^a,\qquad
\sigma_a\sigma_b=\sigma_{ab}.
$$

**Corollary 247.5.** The same finite selection record that determines all additive continuations gives a character of the cyclotomic Galois group. Set $\rho(\sigma_a)=F(a)$. Equation (247.5) makes the assignment independent of the representative. Equations (247.3) and (247.6) make it multiplicative and nonzero. At each prime $p$ outside the divisors of $M$, the classical arithmetic Frobenius formula gives

$$
\boxed{\rho(\operatorname{Frob}_p)=F(p)=\chi(p).}
\qquad (247.8)
$$

The [Kronecker–Weber theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf) places every finite abelian extension of the rationals inside a cyclotomic field. A continuous finite-order rank-one Galois character cuts out just such an extension. Its values can therefore be read through one cyclotomic group. This supplies the converse direction for genuine arithmetic inputs. The proof of finite recurrence alone would leave that step open.

### The precise scope of the result

The [Langlands correspondence](https://janschuetz.perso.math.cnrs.fr/skripte/lecture_notes_arithlang.pdf#page=88) starts with independently specified arithmetic and automorphic objects. Prime reversal is an admissible recursive rule under [R²D Axioms 3 and 4](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4439). It fails the global arithmetic requirement before it can serve as a Galois input. The example establishes the limit of an argument from recursive compatibility alone. The higher-rank correspondence requires further mathematics.

**R²D locates the common requirement.** For a normalized completely multiplicative reading, one fixed finite record of selection multiplicities suffices exactly when the reading is a Dirichlet character. In the first example, that record consists of the parities of just two counts from the muscle calculation. Those two distinctions specify the position in a cycle, the value of a harmonic and the action of every odd prime on $i$.

**Formal verification.** The 147 named theorems accompanying this addendum include Lean 4 and Mathlib proofs of the counting results, the sine identity, the finite and global prime tests, and the character on the cyclotomic Galois group. The identification of the action $\zeta_M\mapsto\zeta_M^p$ with arithmetic Frobenius and the Kronecker–Weber theorem enter as classical results. The [proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum247/PROOFS.md) identifies the exact statements and their dependencies.

[Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum247/THEOREMS.md) · [Lean sources and verification records](https://github.com/r2dscience/r2d-lean/blob/main/Addendum247/README.md) · [Eight-page PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addendum247/R2D-Addendum-247-Arithmetic-Reciprocity.pdf)
