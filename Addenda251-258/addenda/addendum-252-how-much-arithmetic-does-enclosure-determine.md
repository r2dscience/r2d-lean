---
r2d_id: "addendum-252"
title: "R²D Addendum 252 — How Much Arithmetic Does Enclosure Determine?"
subtitle: "From reversible replacements to the choice of an arithmetic action"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 252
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

Four pairs advance in a cycle. Each of 64 allowed replacements moves the pairs in exactly the same order. Each replacement can preserve or reverse the orientation of every pair. Keep every possible pattern of orientations available in two enclosures. Change only how many alternatives realize each pattern.

At the fourth pair, let 38 alternatives preserve orientation in the first enclosure and 56 in the second. The respective net counts are $38-26=12$ and $56-8=48$. In the arithmetic comparison constructed below, Frobenius at $5$ fixes all four roots in the first case and exchanges opposite roots in the second.

**The family of comparisons obtainable from paired replacements is large enough to present every number field. Identifying the arithmetic action of one comparison requires knowing which replacements count together and with what multiplicities.**

![The same 64 alternatives are counted at the fourth pair. The orientation assigned to each alternative changes the net count.](figures/Addenda251-258/252-choices.png)

## 252.1 What is being counted?

At one enclosing boundary, $X$ is the finite domain of compatible realizations, $\pi:X\to Y$ the rule for what counts as One, and $W_i=|\pi^{-1}(i)|$. A second boundary can classify the alternatives implementing a replacement. These are two counts. In the example, the first concerns members of a pair. The second concerns the compatible realizations of its change.

One transitive replacement of least period $m$ already supplies a definite arithmetic. Its powers agree exactly when their exponents agree modulo $m$. Concatenation adds exponents and replacing each mark by the same block multiplies them. Every endomorphism of the cyclic group of replacements is a power map. Pointwise product and composition therefore identify its endomorphism ring with $\mathbb Z/m\mathbb Z$.

Compatibility over all periods under reduction to divisors gives the inverse limit $\widehat{\mathbb Z}$. Retaining one prime tower instead gives $\mathbb Z_\ell$. These results require the indicated cycles and comparisons. The size of a class alone leaves their existence open.

To pass beyond one cycle, take $d\ge1$ classes of two positions. Write $v_j=e_{j,+}-e_{j,-}$ for the independent differences. A reversible update respecting pairs acts by a signed permutation $P_b$. Conversely every signed permutation carries the positions bijectively, by its permutation of labels and its choice of orientation at each source label.

Let $b$ range over a finite list of alternatives, including repetitions. When all ordered sequences of length $r$ are admitted, the signed counts satisfy

$$
B=\sum_b P_b,\qquad B^r=\sum_{b_1,\ldots,b_r}P_{b_r}\cdots P_{b_1}.
$$

This identity follows by distributivity. Restricted compatibility requires a sum over the admitted words. No frequency of physical occupancy enters either count.

## 252.2 A construction for every integer matrix

**Theorem 252.1.** For every $d\times d$ integer matrix $A$, a finite list of reversible updates of $d$ pairs has signed count $B=2A$. Its length can be a power of two.

**Proof.** To obtain $2E_{ij}$, choose a permutation carrying $j$ to $i$, for example the exchange of $i$ and $j$. Use that permutation twice. Keep all orientations on the first copy. Reverse all except the orientation at source $j$ on the second. Every column except $j$ cancels. Reversing both copies produces $-2E_{ij}$.

For each entry take $|A_{ij}|$ copies of the required two alternatives. Concatenating the lists adds their signed counts. If the resulting list has $2k$ entries, append $2^k-k$ pairs of opposite identity matrices. The resulting length is $2^{k+1}$, including when $A=0$.

There is a reason for the factor two. In any sum of signed permutations every column sum has the parity of the length of the list. A single matrix unit in dimension greater than one violates this condition. Doubling gives a uniform construction.

## 252.3 From comparison counts to number fields

Allow rational ratios of counts and finite combinations of passages. A common denominator amounts to comparing repeated copies. A simultaneous orientation reversal changes a sign. Products and sums of the matrix $B$ with rational coefficients then give the commutative algebra $\mathbb Q[B]$, even when the individual updates fail to commute.

**Theorem 252.2.** Among lists for which $B$ has squarefree minimal polynomial, the algebras $\mathbb Q[B]$ are exactly the nonempty finite products of number fields, up to isomorphism.

**Proof.** Factor the minimal polynomial into distinct monic irreducibles over $\mathbb Q$. The Chinese remainder theorem gives one field per factor. Conversely choose an integral primitive element in each field, clearing denominators if necessary. Translate these elements by integers to make their minimal polynomials pairwise different, including for repeated copies of one field. At each step only finitely many translations are forbidden, as the trace varies linearly with the translation. The product $f$ of these polynomials is monic, integral and squarefree. Its companion matrix $A$ represents multiplication by the residue of $x$ in $\mathbb Q[x]/(f)$ in the power basis, so has minimal polynomial $f$. Apply Theorem 252.1 and use $\mathbb Q[2A]=\mathbb Q[A]$.

The comparison maps matter as much as the objects. A unital rational algebra map from $\mathbb Q[B]$ to $\mathbb Q[D]$ is specified by sending $B$ to $h(D)$, where $h$ is a polynomial with rational coefficients and the minimal polynomial of $B$ vanishes at $h(D)$. Identifying substitutions with the same value and allowing all such maps gives the category of nonzero finite étale algebras over $\mathbb Q$ up to equivalence.

Choose a common algebraic closure $\overline{\mathbb Q}$ and consider all readings $E\to\overline{\mathbb Q}$ of these algebras. A permutation of each set of readings, natural for every comparison, acts on the inclusion of every finite subfield of $\overline{\mathbb Q}$. The resulting embeddings agree on overlaps by naturality, so define a field map on their union. The inverse family supplies its inverse. Every reading factors through its finite image, so this automorphism induces the initial family. Conversely every automorphism acts this way. Thus the compatible symmetries recover the absolute Galois group, with the usual dependence on the choice of closure.

The quantifier **all** does considerable work here. The construction ranges over every finite list and every permitted rational comparison. It establishes expressive capacity and leaves the selection of one comparison to the enclosure.

## 252.4 How a prime acts

Retain the integral order $\mathbb Z[B]$. In its reduction modulo $p$, the operation $z\mapsto z^p$ is multiplicative and additive. Indeed cyclic rotation groups the nonconstant ordered $p$-tuples in the expansion of a $p$th power of a sum into orbits of length $p$. Products agree within each orbit by commutativity. Those terms vanish modulo $p$.

When the minimal polynomial stays squarefree modulo $p$, its geometric roots are permuted by arithmetic Frobenius $\lambda\mapsto\lambda^p$. A root of irreducible degree $k$ over $\mathbb F_p$ first returns after $k$ steps. The comparison depends on the integral order and the prime. Rational substitutions need invertible denominators at the chosen prime.

Now implement the opening example. Include each of the 16 sign patterns once. In the remaining 48 rows, let the first $24+m_j$ entries of column $j$ preserve orientation and the rest reverse it, where

$$
(m_1,m_2,m_3,m_4)=(1,1,1,a),\qquad a\in\{6,24\}.
$$

There are $32+m_j$ preserving and $32-m_j$ reversing alternatives in each column. After dividing the signed count by two, the operator $C_a$ carries

$$
v_1\longmapsto v_2\longmapsto v_3\longmapsto v_4\longmapsto a v_1.
$$

The first four vectors in this orbit form a basis, and $C_a^4=aI$. Hence its shortest monic relation is $x^4-a$. The four roots of this equation are new arithmetic readings. They have their own classification into opposite pairs. At $5$ the normalization by two is invertible, and $x^5=ax$ on the roots.

| Fourth count $a$ | Frobenius on roots at $5$ | Fixed roots minus fixed pairs |
|---|---|---|
| $6$ | Identity | $4-2=2$ |
| $24$ | Half-turn | $0-2=-2$ |

Both lists have 64 entries and realize precisely the same set of allowable changes. The multiplicities of their implementations distinguish the arithmetic actions.

## 252.5 Exactly two actions survive a stronger test

Keep the four roots, the two opposite pairs and all their permitted permutations. To compare the same pair labels, use $x^2$ for $x^4=6$ and $y^2/2$ for $y^4=24$. Both have labels $\pm\sqrt6$. Let $\chi_d(g)=g(\sqrt d)/\sqrt d$.

**Theorem 252.3.** Up to relabeling preserving the pairs, exactly two continuous actions of $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ on these positions satisfy all three conditions below.

1. The action is unramified at every prime greater than three.
2. Its action on the two labels is $\chi_6$.
3. Its determinant on the plane of the two differences is $\chi_{-1}$.

The two equations in §252.4 realize the actions. A single binary comparison at $5$ selects between them.

**Proof.** Write $r$ for a quarter-turn, $s$ for reflection in a vertex axis and $z=r^2$ for the half-turn in the order-eight group of pair-preserving permutations. On $r^ks^b$ the two characters are $(-1)^k$ and $(-1)^b$. Their common kernel is the center $\{1,z\}$.

Set $\alpha=\sqrt[4]6>0$. The polynomial $x^4-6$ is Eisenstein at $3$ and adjoining $i$ doubles the degree of the real field. Its splitting field thus has the full order-eight group. On the roots $i^j\alpha$, squaring records $\chi_6$, and the action on $i$ records the determinant. The polynomial discriminant has no prime factors outside $2,3$.

Every other lift differs from this one by a character in the center, since both quotient coordinates are fixed. The quadratic discriminant formula leaves the square classes represented by

$$
d\in\{1,-1,2,-2,3,-3,6,-6\}.
$$

Conversely each such twist works. Conjugation by $s$ changes the central sign by $\chi_6$, and conjugation by $r$ changes it by $\chi_{-1}$. These generate all inner changes. The two orbits of twists are therefore $\{\pm1,\pm6\}$ and $\{\pm2,\pm3\}$. The second is represented by $\sqrt2\,\alpha$, whose fourth power is $24$. The two rows of §252.4 distinguish them.

## 252.6 A test inside the proposed absolute shtuka

The proposed `ShtukaOf` specification takes a representation $\rho$ as input. Retain the trace functional and candidate family of lattice data but forget which matrix was assigned to each Galois element. Can the remaining tests select between these two representations?

**Proposition 252.4.** In the cited formulation, for a fixed ambient system, coefficient prime and scale parameters, the two actions admit the same such candidates after the natural identification of their matrix algebras.

**Proof.** On the plane of differences the half-turn is $-I$. Thus the second representation is $\chi_2\rho$. Multiplying each generator by a scalar sign preserves the integral algebra it generates, with its matrix trace functional. The twist is unramified at every $p>3$. The definition of `GoodPrime` restricts the tests to those primes. Thus the good-prime and Frobenius-lift tests agree. The conjugations by powers of Frobenius agree because the scalar cancels.

For the remaining vector tests, the definition of `Vec` passes through `Bdd` to `Mor`. The latter compares a combined flag $A$ with its transport by the shear $S_f(x,y)=(x,y+f(x))$. Negation gives $S_{-f}=S_f^{-1}$. On the finite residue sets, relabeling preserves rank and meets, hence every joint upper-tail probability of the two flags. It therefore preserves the joint law and in particular the root-mean-square distance between the flags. Reduction commutes with relabeling. At each comparison before taking limits,

$$
d(A,S_f A)=d(S_f A,A)=d(A,S_f^{-1}A).
$$

The vector tests agree even when the signs vary with the index. This covers the short-vector condition and its use in testing uniqueness against competing lattices. The other lattice, scale and algebra conditions now compare the same data.

At $5$ the marked matrices are $I$ and $-I$. The trace functional is shared, yet its values on those matrices differ. Equality of the candidate tests neither assumes their existence nor alters uniqueness for a given input. The choice of arithmetic action remains consequential. Addendum 253 turns to the geometry needed to compare its replacements.

## 252.7 Proof scope and sources

In `R2D.Addendum252`, `reversible` checks the actual permutations of positions. `matrix_unit`, `finite_program` and `binary_realization` construct and verify Theorem 252.1 for arbitrary finite dimension. `full_support`, `two_lists`, `cyclic_basis`, `fourth_power`, `prime_step` and `distinct_readings` establish the finite count and operator calculations. `lift_classes` and `both_classes` verify the two orbits in the square-class coordinates after the arithmetic reduction. `inverse_cost` proves the isometry identity. The field and category arguments, the reduction to quadratic twists and the application to the proposed flag system are mathematical arguments in the text.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458), and Addenda 248–251.
- The Stacks Project, [Primitive element](https://stacks.math.columbia.edu/tag/030N) and [Schemes étale over a point](https://stacks.math.columbia.edu/tag/04JI).
- `constantterm/gln`, [reference and vector tests](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28083-L28150) and [representation-indexed conditions](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28644-L28689).

[Lean source for Addendum 252](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum252.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-252.pdf)
