---
r2d_id: "addendum-203"
title: "R²D Addendum 203 — Primes Before Arithmetic Entropy"
subtitle: "Elementary enclosing replacement, prime entropy units, and the logarithmic multiplicity of the integers"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 203
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-24"
promotion_basis: "explicit_author_authorization_2026-12-24"
date: "2026-12-24"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 24, 2026  
**Status:** Author-approved for canon publication

**Why are the primes the natural units of entropy in the arithmetic of the integers?**

Addendum 173 identified a prime through the compatibility of recurrence counts, rather than through the independent existence of factors. Addendum 189 expressed a shared arithmetic count by a logarithmic comparison in the geometry of entropy. Addendum 202 distinguished the multiplicity admitted by a receiving boundary from the complete multiplicity of its subordinate continuations.

I return to the arithmetic question. Is the appearance of the primes in an entropy expression a consequence of imposing numerical factorization on a count, or can the elementary increments be derived from the native organization of the count itself? The distinction matters. If the former were the complete explanation, the parts would once again define the whole.

## 203.1. What is indivisible in a logarithmic count?

The foundational relation is

$$
W_{n,i}=\left|\pi_n^{-1}(i)\right|.
\qquad (203.1)
$$

The enclosing classification $\pi_n$ defines the distinctions that can be counted within the class $i$. The One is the multiplicity of its compatible realizations. The ones are not independently defined constituents whose addition produces the One.

For a nonempty finite count, write the dimensionless entropy as

$$
s(W)=\ln W.
\qquad (203.2)
$$

If the enclosing boundary admits every pairing of two receiving counts $a$ and $b$, its joint count is $ab$. The logarithmic reading then satisfies $s(ab)=s(a)+s(b)$. This is an identity of readings of a count, not a law by which the two subordinate domains create their enclosure. Indeed a strictly increasing reading $s$ of positive integer counts with the product-to-sum property must be a positive multiple of $\ln W$: compare $a^k$ with $2^{\lfloor k\log_2 a\rfloor}$ and $2^{\lfloor k\log_2 a\rfloor+1}$, divide the resulting inequalities for $s(a^k)$ by $k$, and let $k$ increase.

**Theorem 203.1 (prime logarithmic irreducibility).** In the additive monoid of logarithms of positive integer counts, the nonzero elements that cannot be expressed as a sum of two positive elements are precisely $\ln p$ for prime integers $p$. Every positive integer count admits the unique numerical reading

$$
\boxed{\ln W=\sum_{p\ \mathrm{prime}}v_p(W)\ln p.}
\qquad (203.3)
$$

**Proof.** If $W=ab$ with $a,b>1$, then $\ln W=\ln a+\ln b$. Conversely, if such an equality holds for integer $a,b>1$, injectivity of the logarithm gives $W=ab$. Thus an additive atom corresponds exactly to a prime count. The fundamental theorem of arithmetic then gives (203.3), with only finitely many nonzero summands and with unique integer coefficients. $\square$

Here I have identified the arithmetic atoms of an entropy reading. I have not derived that a boundary of multiplicity six must admit a two-count domain and a three-count domain. Its logarithm has those numerical summands, whether or not the boundary admits that replacement. The next question is when the identification is native.

## 203.2. Which reclassifications does a recurrence admit?

Take a complete cyclic recurrence with $N$ positions as in Addendum 173. The integer marks are a presentation of its distinctions; the marks are not independent entities. Require that the receiving classification regard the same pair of distinctions as equivalent under any common advance of the recurrence. Lift this equivalence to the nonnegative marks and denote it by $\sim$:

$$
u+1\sim v+1\quad\Longleftrightarrow\quad u\sim v,
\qquad 0\sim N,\quad N>0.
\qquad (203.4)
$$

This condition makes the classification relative to recurrence rather than to the arbitrary choice of a start.

**Theorem 203.2 (classification of cyclic receiving counts).** Under (203.4) there is a unique positive divisor $d$ of $N$ for which

$$
u\sim v\quad\Longleftrightarrow\quad
u\equiv v\pmod d.
\qquad (203.5)
$$

The number of receiving distinctions is $d$. Conversely, every positive divisor of $N$ defines a classification satisfying (203.4).

**Proof.** Let $d$ be the least positive return equivalent to zero; it exists because $N$ is a return. By simultaneous advance, $x\sim x+d$ for every mark $x$. Repeating this relation gives $x\sim x\bmod d$. If two unequal residues below $d$ were equivalent, simultaneous cancellation of their common smaller mark would give a positive return smaller than $d$, contradicting minimality. Hence equivalence holds precisely for equal residues. In particular, $0\sim N$ implies $d\mid N$. Every residue from zero through $d-1$ appears in the complete recurrence, and no other residue does, so the receiving count is $d$. Uniqueness follows because $d$ is the least positive return. For the converse, residue equality modulo any $d\mid N$ obeys simultaneous advance and the required return. $\square$

The admissibility condition is substantive. In a complete cyclic model that admits every such classification, the receiving counts form the full positive-divisor lattice of $N$. An enclosure may retain fewer classifications. For instance, a four-mark domain required to preserve its equivalence under every permutation admits only the indiscrete and the discrete classification: identifying any distinct pair forces identification of every distinct pair. Its entropy remains $\ln 4=2\ln 2$, but it admits no intermediate two-class replacement under that condition. Thus numerical factorization alone does not establish compatible replacement.

## 203.3. When is a compatible replacement elementary?

In the full cyclic classification lattice, a receiving count $e$ refines a count $d$ precisely when $d\mid e$. The map from the $e$ distinctions to the $d$ distinctions reduces their residues modulo $d$. Each receiving class has $e/d$ compatible distinctions at the finer boundary. The relative entropy is

$$
\Delta s=\ln e-\ln d=\ln(e/d).
\qquad (203.6)
$$

**Theorem 203.3 (prime-index replacement).** Let $d,e$ divide $N$, with $d\mid e$ and $d<e$, and suppose all stable classifications are admitted. The refinement between the counts $d$ and $e$ has no admissible intermediate receiving classification if and only if

$$
\boxed{e/d\ \text{is prime}.}
\qquad (203.7)
$$

Every chain of elementary refinements between these counts has the same multiset of prime indices, and the sum of its logarithmic increments is $\ln(e/d)$.

**Proof.** Write $e=dq$. If $q$ has a proper divisor $a>1$, the count $da$ is strictly between $d$ and $e$ and divides $e$; hence it divides $N$ and its classification is admitted. Conversely any intermediate receiving count $f$ is divisible by $d$ and divides $e$, so $f/d$ is a proper divisor of $q$ greater than one. An elementary refinement therefore has prime index. In a complete chain the product of the successive indices telescopes to $e/d$, and their logarithms sum to (203.6). Uniqueness of prime factorization fixes the multiset of indices, not their order. $\square$

For a recurrence of length 12, the chains $1,2,4,12$ and $1,3,6,12$ differ in their intermediate receiving boundaries but both have the logarithmic increment $2\ln 2+\ln 3$. These are possible nested readings, not assertions of a physical time sequence. In R²D the larger enclosure defines the compatible reclassifications. Multiplying their indices is a read of what the enclosure admits.

This is more specific than Theorem 203.1. It identifies the elementary boundary-to-boundary distinction, subject to the completeness of the cyclic classification lattice. Closure can carry an entire subordinate recurrence as one receiving distinction without its subordinate identity being retained.

## 203.4. Which entropy is shared between two counts?

Consider two receiving classifications of sizes $a,b>0$ in one complete cyclic enclosure of length a multiple of $\operatorname{lcm}(a,b)$. A joint realization does not consist of an arbitrarily chosen position from each count. Both positions are readings of the same enclosing mark:

$$
J_{a,b}=\{(u\bmod a,u\bmod b):0\le u<L\},
\qquad L=\operatorname{lcm}(a,b).
\qquad (203.8)
$$

**Theorem 203.4 (shared enclosing multiplicity).** Write $g=\gcd(a,b)$. A pair of residues $x,y$ is jointly admitted precisely when $x\equiv y\pmod g$. The joint count is $L$, while the largest common stable receiving quotient has $g$ distinctions. Their entropy readings satisfy

$$
\boxed{\ln |J_{a,b}|+\ln g=\ln a+\ln b.}
\qquad (203.9)
$$

The native pair domain is the complete Cartesian product if and only if $g=1$.

**Proof.** Each common mark has the same residue modulo $g$ in both readings. Conversely the generalized Chinese remainder theorem produces a common mark modulo $L$ for every pair satisfying this equality. Two marks produce the same pair exactly when their difference is divisible by both $a$ and $b$, and thus by $L$; the $L$ marks in (203.8) give distinct pairs. A stable common quotient must have count dividing both $a$ and $b$, and $g$ itself is such a quotient, so it is greatest in the divisibility ordering. The identity $gL=ab$ gives (203.9). When $g=1$ every pair is compatible; if $g>1$, the pair $(0,1)$ is not. $\square$

For powers of one prime the joint and shared readings are respectively

$$
\begin{aligned}
s(J_{p^k,p^\ell})&=\max(k,\ell)\ln p,\\
s_{\rm shared}(p^k,p^\ell)&=\min(k,\ell)\ln p.
\end{aligned}
\qquad (203.10)
$$

The logarithm of the shared count is precisely the excess that would be counted by treating the two native readings as independent. This is an arithmetic instance of the distinction between complete and receiving multiplicity developed in Addendum 202. It recovers the prime-weighted common count in Addendum 189 without taking information as a primitive. A symbol describing the common distinction is not what makes the two readings compatible.

## 203.5. What changes when the enclosing arithmetic count is extended?

Return to the receiving positions of Addendum 173. The entire domain of compatible simultaneous readings of lengths one through $n$ has one full joint recurrence of length

$$
R_0=1,\qquad
R_n=\operatorname{lcm}(1,2,\ldots,n)
=\operatorname{lcm}(R_{n-1},n).
\qquad (203.11)
$$

This is the count of jointly permitted positions, not the product of all subordinate counts. At a fixed former joint position, the compatible positions of the new length number $n/\gcd(n,R_{n-1})$, by Theorem 203.4. Thus the ratio $R_n/R_{n-1}$ counts the additional compatible distinctions of that extension.

**Theorem 203.5 (arithmetic entropy growth).** For every $n\ge1$, the new multiplicity relative to the preceding joint boundary is

$$
\frac{R_n}{R_{n-1}}=
\begin{cases}
p,&n=p^k,\quad p\ \mathrm{prime},\ k\ge1,\\
1,&\text{otherwise}.
\end{cases}
\qquad (203.12)
$$

Consequently, with $\Lambda$ denoting the von Mangoldt function and $\psi$ the second Chebyshev function,

$$
\boxed{\begin{aligned}
\ln R_n-\ln R_{n-1}&=\Lambda(n),\\
\ln R_n&=\psi(n)=\sum_{j=1}^{n}\Lambda(j).
\end{aligned}}
\qquad (203.13)
$$

**Proof.** A prime power $p^k$ with $k\ge1$ divides $R_n$ exactly when $p^k\le n$: the valuation of a least common multiple is the maximum of the valuations of its entries, and $p^k$ itself occurs among those entries if the bound holds. A length $n$ that is not a prime power contributes no new prime-power divisor; all its positive prime-power divisors already occur at a smaller length. Therefore it divides $R_{n-1}$ and the recurrence length is unchanged. If $n=p^k$, the previous recurrence includes $p^{k-1}$ but not $p^k$; the least common multiple introduces exactly one further factor $p$. Taking logarithms gives the first identity of (203.13), and telescoping from $R_0=1$ gives the second. $\square$

A prime length introduces every one of its positions at each former joint position. A higher prime power introduces only $p$ positions there; the former boundary already admits the lower power. The new distinction is a prime-index replacement in either case. At lengths divisible by several distinct primes, all their prime-power distinctions are already available in the joint count.

For example, $R_5=60$, $R_6=60$, $R_7=420$, $R_8=840$, $R_9=2520$, and $R_{10}=2520$. The changes at seven, eight, and nine have increments $\ln 7$, $\ln 2$, and $\ln 3$, respectively.

The identities in (203.12) and (203.13) are classical arithmetic identities. What this addendum supplies is their common interpretation within the R²D counting architecture: $\Lambda(n)$ is the elementary logarithmic multiplicity admitted upon extending the joint recurrence boundary. The derivation does not require a probability of prime occurrence, a model of information transport, or a separate geometry imposed on the prime counts. It does not derive the distribution of primes or prove the Riemann hypothesis.

## 203.6. The distinction between an entropy unit and an entropy quantum

The elementary prime units are $\ln p$, not copies of a common universal discrete unit of entropy. For example, if $\ln 2$ and $\ln 3$ were integer multiples of the same positive unit, their ratio would be rational. This would imply $2^r=3^s$ for some positive integers $r,s$, contrary to unique factorization.

In addition, the signed logarithmic comparison between two positive integer counts need not itself be the logarithm of a positive integer. In Addendum 200 the elementary center-to-neighbor comparison satisfies

$$
\ln(1+1/m)\longrightarrow 0.
\qquad (203.14)
$$

Hence arithmetic irreducibility of exact integer refinements does not impose a positive lower bound on all relative entropy comparisons. A physical entropy reading also requires the applicable background calibration. The prime-count result by itself introduces no physical entropy quantum.

## 203.7. Formalization and scope

The companion Lean 4 development proves the five theorem groups: logarithmic irreducibility and the factorization sum; classification of all shift-stable equivalence relations on a recurrence (including its converse and receiving count); prime-index covers and order-independent prime multisets; the compatible residue-pair criterion and joint/shared count identity; and prime-power increments of the recursive least common multiple and the von Mangoldt sum. The formal hypotheses specify the positive count domains, and the full divisor lattice is the model of admissible replacements in the cover theorem.

Independent finite checks enumerate stable partitions of small cyclic domains, proper refinement intervals, simultaneous residue readings and the prime-power increments of the joint recurrence. These checks are illustrations and regression tests, not the proofs of the general statements.

Theorems 203.1 and 203.5 hold arithmetically without positing a physical system. Theorems 203.2--203.4 identify the compatible replacement structure of the specified cyclic model. Arbitrary enclosing boundaries need not admit the complete cyclic lattice. The mathematical results are therefore sufficient to identify precisely the arithmetic case in which the logarithmic atoms of the count are also the elementary increments of its enclosing replacement.

## 203.8. Conclusion

The primes are the natural units of arithmetic entropy because prime indices are the irreducible increments of the complete cyclic classification lattice. Every extension of the joint integer recurrence either preserves its multiplicity or introduces one prime increment.

The distinction is not that prime numbers independently exist and assemble a larger count. It is that an enclosing compatibility defines a count whose elementary successive classifications have prime index. The logarithmic read of that count identifies the primes.

**The primes do not generate arithmetic entropy. Enclosing compatibility defines the elementary distinctions whose logarithmic readings are the prime units of entropy.**

### Canonical references

- Part I, foundational relation and recursive replacement.
- Addendum 173, *What Is a Prime Number?*
- Addendum 189, entropy as squared length.
- Addendum 200, projected gravitational count and logarithmic multiplicity.
- Addendum 202, *Recursive Replacement Before Gravitational Entropy*.
