---
r2d_id: "addendum-251"
title: "R²D Addendum 251 — What Must Langlands Preserve?"
subtitle: "When local agreement requires a further distinction in a common enclosure"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 251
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

At one prime, five roots cycle. At another, two exchange places while three remain fixed. Both replacements have harmonic descriptions. Suppose we know those descriptions at every prime, with complete agreement between the arithmetic and automorphic readings. Can we identify which realizations the enclosure counts together as One?

In the example below every unramified prime separately admits a classification accounting for the entire local spectrum. Two primes together rule out a common classification of that dimension. One more represented distinction resolves the obstruction. Its transformation is already encoded in the original data.

**A matching local factor preserves the difference between two return counts at every depth. Realizing all those differences in one enclosing classification imposes an additional condition.**

![Two separate local realizations in four dimensions. One common enclosure must represent both primes.](figures/Addenda251-258/251-two-primes.png)

## 251.1 The differences within One

At a fixed boundary let $\pi:X\to Y$ be the classification of a finite nonempty set of compatible realizations. Retain all and only the classes having nonempty fibers. No observation of occupancy is needed. For $y\in Y$ write $F_y=\pi^{-1}(y)$ and $W(y)=|F_y|$. Each $F_y$ counts as One.

Suppose a finite group $G$ acts by reversible replacements, with

$$
\pi g_X=g_Y\pi.
$$

This is a computation on classes. Choose any representative, update and classify. The answer agrees with updating the class directly, however many times the replacement is repeated. The reversible comparison can be extracted from a more extensive history as in Addendum 249.

Give each realization a basis vector $e_x$ and send it to $e_{\pi(x)}$ by a linear map $\pi_*$. The full space of within-class differences is

$$
V_\pi=\ker(\pi_*:\mathbb C[X]\to\mathbb C[Y]),
\qquad d=\sum_{y\in Y}(W(y)-1).
$$

Here $d$ is its dimension. Within a class, subtract the average of the basis vectors from each vector. The resulting points are the vertices of a centered regular simplex whenever $W(y)>1$. Distinct simplices have orthogonal spans. The class computation, this geometry and the harmonic decomposition below all refer to the same replacement.

**Theorem 251.1.** For every $g\in G$ and every integer $r\ge 1$,

$$
D_g(r)=|\operatorname{Fix}(g_X^r)|-|\operatorname{Fix}(g_Y^r)|
=\operatorname{tr}(g^r\mid V_\pi)=\sum_{j=1}^d\lambda_j(g)^r,
$$

where the $\lambda_j(g)$ are the eigenvalues on $V_\pi$, with multiplicity.

**Proof.** Choose one reference $s(y)$ per class. The differences $e_x-e_{s(y)}$ for $x\in F_y$ other than $s(y)$ form a basis. Their diagonal coefficients after $r$ steps are

$$
\mathbf 1_{\{g_X^r x=x\}}-\mathbf 1_{\{g_X^r s(y)=x\}}.
$$

The omitted reference contributes zero to this formula. Sum over the entire fiber. The second indicator contributes exactly once if $g_Y^r y=y$, and zero otherwise. Summing over classes gives the two fixed counts. A finite-order complex operator is diagonalizable, giving the last equality.

For a second compatible classification $\sigma:Y\to Z$, the returns from $X$ to $Z$ add the differences for $X$ to $Y$ and $Y$ to $Z$. In fact $V_{\sigma\pi}\simeq V_\pi\oplus V_\sigma$. The map $\pi_*$ on $V_{\sigma\pi}$ has kernel $V_\pi$, and averaging over fibers gives an equivariant section on $V_\sigma$. An irreducible full difference space therefore admits no such subdivision into two nonzero stages.

## 251.2 The local factor records every return

Specify one finite Galois action over $\mathbb Q$. At an unramified prime $p$ choose arithmetic Frobenius $g_p$. Conjugating this choice leaves all the counts unchanged. At a prime where the automorphic factor matches the Artin factor in this convention put

$$
L_p(T)=\det(1-Tg_p\mid V_\pi)^{-1}
=\sum_{n\ge0}L_nT^n,\qquad L_0=1.
$$

**Theorem 251.2.** The local factor and sequence $D_n=D_{g_p}(n)$ for $n\ge1$ determine one another.

**Proof.** The formal logarithmic derivative gives

$$
T\frac{L_p'(T)}{L_p(T)}
=\sum_j\frac{\lambda_j T}{1-\lambda_j T}
=\sum_{n\ge1}D_n T^n.
$$

Equating coefficients after multiplying by $L_p$ gives the recursion

$$
nL_n=D_n+\sum_{j=1}^{n-1}D_j L_{n-j}.
$$

Every index in the sum is smaller than $n$. Given one sequence, induction recovers the other. The coefficients are integral here because the reference-difference basis gives integral matrices. For two modes $\alpha,\beta$, the second return is $\alpha^2+\beta^2$ while $L_2$ also includes $\alpha\beta$.

For a specified common finite Galois quotient, Chebotarev supplies every conjugacy class outside any finite exceptional set. The matched factors then determine the character, hence the complex representation. The inverse question asks whether that representation can account for **all** differences in some single $\pi$.

## 251.3 A finite inverse criterion

Delete singleton classes together with their members. They contribute zero and form an invariant family. If $m$ active classes remain, then $m\le d$ and $|X|=m+d\le 2d$. Any element acting trivially on $V_\pi$ fixes every active position, since equality of $e_{gx}-e_{gx'}$ with $e_x-e_{x'}$ for distinct members of one class fixes both labels.

**Proposition 251.3.** Write $P_H=\mathbb C[G/H]$ for a subgroup $H\le G$. A representation $V$ occurs as a full difference space precisely when its character is

$$
\chi_V=a\,\mathbf 1+\sum_{K<H\le G} b_{K,H}
          (\chi_{P_K}-\chi_{P_H}),
\qquad a,b_{K,H}\in\mathbb Z_{\ge0}.
$$

**Proof.** Over one target orbit $G/H$, the fiber at $H$ decomposes into $H$-orbits $H/K_i$ for $1\le i\le s$. Their source orbits are $G/K_i$. Subtracting the target gives $\sum_i(P_{K_i}-P_H)+(s-1)P_H$ in the representation ring. Expand $P_H$ as $\mathbf1+(P_H-P_G)$ and discard zero differences. Conversely each difference is realized by $G/K\to G/H$. Two fixed positions over one class realize $\mathbf1$. Disjoint union adds the characters, and equality of characters gives isomorphism. Each generator has positive dimension, so the search for coefficients at fixed rank is finite.

## 251.4 Two primes that cannot share four dimensions

Consider the quintic

$$
f(x)=x^5-x^3-x^2+x+1.
$$

Its Galois group is $S_5$. Calegari's Theorem 5.1 proves automorphy for every complex representation of this group in this example. Let $U$ be the standard four-dimensional sum-zero space of the five roots, let $\varepsilon$ be the sign character and take $V=\varepsilon\otimes U$. Its trace is

$$
\chi_V(g)=\varepsilon(g)\bigl(|\operatorname{Fix}(g)|-1\bigr).
$$

At $2$ the reduced polynomial has neither a root nor the irreducible quadratic $x^2+x+1$ as a factor. It is irreducible, giving a five-cycle of trace $-1$. At $89$ the reduction is

$$
(x+4)(x+26)(x+27)(x^2+32x+20).
$$

The quadratic discriminant is $54$ modulo $89$, and $54^{44}\equiv-1\pmod{89}$. Thus Frobenius is a transposition of trace $-2$.

Each reading works alone. For the five-cycle put all five positions in one class. For the transposition take four pairs, reverse three internally and leave the fourth unchanged. The two fixed positions minus four fixed classes give $-2$ at odd powers. All eight positions return at even powers, giving $4$.

**Theorem 251.4.** No single rank-four classification realizes $V$.

**Proof.** The trace $-2$ forces at least two active classes. There are at most four. An action of order dividing five fixes each of these classes. Every class has size at most four, since one of the four dimensions is already required elsewhere. The same order argument fixes every member of each class. This would give trace $4$ at $2$, contradicting $-1$.

The obstruction concerns the whole representation. Even if one starts with a larger finite Galois quotient, the kernel acts trivially on every active position by §251.3. The action therefore descends to the given image.

## 251.5 The common orientation

The determinant of $U$ is $\varepsilon$. Twisting four coordinates by the sign preserves this determinant. Introduce two alternatives per root and let

$$
\pi(i,s)=i,\qquad g(i,s)=(g i,\varepsilon(g)s),
\qquad s\in\{-1,1\}.
$$

The difference $u_i=e_{(i,1)}-e_{(i,-1)}$ moves to $\varepsilon(g)u_{gi}$. The sum of the five differences spans the sign line, and the sum-zero component carries $V$. Consequently

$$
\boxed{V_\pi\simeq V\oplus\det V.}
$$

The additional line records the orientation common to all five pairs. At every power, fixed labels contribute their number times the common sign to the return difference. Subtracting the sign line recovers the original four-dimensional trace.

**Theorem 251.5.** For $n\ge5$ let $V_n=\varepsilon\otimes U_n$ be the corresponding signed standard representation of $S_n$. Each cyclic restriction is a full difference space. A single $S_n$ classification containing $V_n$ requires at least $n$ dimensions, attained by the $n$ pairs above. At this minimum the added character must be $\varepsilon$.

**Proof.** For an even permutation use one class of $n$ positions. For an odd permutation use cycle spaces $C_j$ of length $j$. A sign twist leaves an even cycle space isomorphic to itself, by listing its eigenvalues. An odd cycle of length $k$ becomes $C_{2k}-C_k$, realized by reduction from a $2k$-cycle onto a $k$-cycle. The order of the permutation is divisible by $2k$. Choose one even cycle, which must exist. Remove the common sign line there by writing $C_j-\varepsilon=(C_j-C_2)+\mathbf1$. Realize the first difference by reduction and the trivial line by two fixed positions over one. For each remaining even cycle use two copies over one copy. This works for all powers.

In rank $n-1$ a transposition has trace $-(n-3)$, so $n-3\le m\le n-1$. Each class has size at most $(n-1)-m+2\le4$. The simple group $A_n$ acts trivially on fewer than $n$ objects, since its order exceeds $(n-1)!$. It fixes the classes and then their members, contradicting its action on $V_n$. The signed pairs attain rank $n$. Any added line is trivial or sign since transpositions are conjugate involutions generating $S_n$. Each transitive difference in §251.3 has no invariant vector, so a trivial line would come from the explicit trivial summand and could be removed. This contradicts the rank bound.

At the minimum the transposition trace now implies $m\ge n-2$. Again each class has at most four members. The alternating-group argument forces $m=n$, so every class is a pair and all pairs form one orbit. Orient each pair using the sign eigenvector. Its coordinates agree up to sign by transitivity. After this choice every replacement transports orientations by the common sign. Untwisting, the action on pair labels has the ordinary permutation character. It is faithful and gives an automorphism of $S_n$ carrying transpositions to transpositions. Such an automorphism relabels the vertices. Indeed the largest families of pairwise intersecting edges of the complete graph are its stars, since a family without a common vertex has size at most three. The stars identify the vertices and their intersections identify the edges. This also proves uniqueness at $n=6$.

## 251.6 What the comparison establishes

In this example the determinant was already readable from the spectrum. Representing it by an additional difference made a common enclosure possible. In general the spectrum can leave the class assignments open. To recover a given incidence relation exactly, retain the inclusion of function algebras $\pi^*:\mathbb C^Y\hookrightarrow\mathbb C^X$. Their primitive idempotents are the individual indicators, and $\pi^*\delta_y=\sum_{x\in F_y}\delta_x$ identifies every member of each class.

A harmonic mode gives a phase per replacement. A frequency in physical units also requires the cycle and its clock. Addendum 252 asks what further arithmetic an enclosing comparison can supply.

## 251.7 Proof scope and sources

In `R2D.Addendum251` the theorems `class_power`, `return_identity` and `return_tower` verify the iterated class computation, basis-diagonal count and additive return law. `same_factor_iff` proves both directions of the integral coefficient recursion under the displayed matching relation. `forces_one` treats the prime-cycle count bound. `no_simultaneous_action` derives the quintic contradiction directly from actions on arbitrary lists of fibers, the two traces and the fifth-power identities. `pair_power` and `signed_completion` verify the signed construction at every depth. The tests `quintic_at_2` and `quintic_at_89` check the two reductions. After the sign completion, `forces_five_pairs` derives five active classes of size two from the rank, fifth-power laws and traces $0,-3$. The representation-theoretic identifications, the general $S_n$ theorem and the arithmetic inputs are proved in the text or cited below.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458), and [Addendum 250](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-250-the-enclosing-origin-of-higher-dimensional-arithmetic-representations.md).
- F. Calegari, [The Artin Conjecture for some $S_5$-extensions, Theorem 5.1](https://arxiv.org/pdf/1112.1152#page=11).
- A. V. Sutherland, [Chebotarev density theorem, Theorem 28.9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6).

[Lean source for Addendum 251](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum251.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-251.pdf)
