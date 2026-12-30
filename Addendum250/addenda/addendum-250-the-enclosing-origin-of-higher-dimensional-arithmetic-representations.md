---
r2d_id: "addendum-250"
title: "R²D Addendum 250 — The Enclosing Origin of Higher-Dimensional Arithmetic Representations"
subtitle: "How the distinctions within pairs determine the dimension, trace and determinant of a reversible action"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 250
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

**The same four positions can require one linear dimension or two. The enclosing rule decides.** A single complex number can identify every step around a four-position cycle. Allow the members of each opposite pair to exchange independently, and a faithful linear representation requires two dimensions.

The sign recovered from the numbers of ways to bind one and two molecular motors reappears as the determinant of this representation. Its trace counts the individual positions fixed by a replacement and subtracts the number of enclosing pairs it fixes. Together they give the local polynomial in a two-dimensional case of Langlands reciprocity.

## 250.1. What the sign leaves unresolved

The primes 17 and 73 give the same answer in Addendum 248. Both leave remainder one upon division by four. The arithmetic character $\chi_4$ gives $+1$ at both.

Group the four roots of $x^4=2$ into pairs with the same square. In arithmetic modulo each prime $p$, the operation $x\mapsto x^p$ permutes the roots in a field containing them all. At 17 it exchanges the members of both pairs. At 73 it fixes every member.

![At 17 both pairs exchange their members. At 73 both pairs keep their members in place. The determinant agrees and the traces differ.](figures/Addendum250/twoprimes.png)

The numbers 0 through 3 label the four roots. The letters $A$ and $B$ identify their pairs. Follow the arrows from the top row to the bottom. Each reversal contributes a minus sign. Two reversals give the same product as two agreements. Keeping the two distinctions separately reveals what the product loses.

**The enclosure specifies which differences a description must preserve.** We can determine the minimum dimension before assigning a numerical multiplicity to any position or asking which possibilities are physically occupied.

<!-- page -->

## 250.2. The four positions and their enclosing pairs

In Addendum 248 a replacement $R$ and its inverse $L$ were distinguishable, while applying either twice gave the same effect. With $E$ the unchanged effect and $H=R^2$, the four positions were

$$
E,\ R,\ H,\ L \qquad\text{or equivalently}\qquad 0,\ 1,\ 2,\ 3.
$$

Retain the distinction between the pairs

$$
A=\{0,2\},\qquad B=\{1,3\}.
$$

The two alternatives in a pair can be distinguished at the subordinate comparison. At the enclosing comparison they count together as One. This is the classification described in [Part I, Axioms 3 and 4](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4439).

Addendum 249 distinguished an inverse on a retained comparison from a reversal of the entire physical history. Here we work on the retained comparison. **Permit every reversible replacement that takes a complete pair to a complete pair.** The operation may exchange the two pairs. Its identity as an operation remains available when we compare compositions.

**Theorem 250.1.** Exactly eight replacements meet this requirement. They are all the maps

$$
\boxed{g(k)=b+\epsilon k\pmod4,\qquad b\in\{0,1,2,3\},\quad\epsilon=\pm1.}
\qquad (250.1)
$$

**Proof.** The image of position 0 can be any position $b$. The image of 2 must be its opposite, $b+2$. There are two remaining choices for the image of 1, namely $b+1$ and $b-1$. The image of 3 is then forced. All eight choices preserve the pairing. $\square$

Write $R(k)=k+1$ and $S(k)=-k$. Every permitted action is a power of $R$ or a power of $R$ followed by a reflection. Direct composition gives

$$
R^4=S^2=E,\qquad SRS^{-1}=R^{-1}.
\qquad (250.2)
$$

The last identity makes the order of operations consequential. Applying $S$ before $R$ sends 0 to 1. Applying $R$ before $S$ sends 0 to 3.

These operations form the dihedral group of order eight. A square is a familiar geometric realization. The classification into pairs supplied the group before we drew a square.

<!-- page -->

## 250.3. Why one dimension fails

Addendum 248, §248.8, ended with an obstruction. In a one-dimensional complex representation, every replacement acts by multiplication by a nonzero scalar. Scalars commute. Applying any such representation $h$ to (250.2) gives

$$
h(R)=h(R^{-1}),\qquad h(H)=h(R)^2=h(E).
$$

Every scalar character identifies the two actions in the opening figure. Even a complete list of scalar characters of this group loses that distinction.

**Theorem 250.2.** The minimum dimension of a faithful complex linear representation of these replacements is two. The representation given below is irreducible.

**Proof.** Give each position $k$ a formal basis vector $e_k$. Retain one signed difference within each pair,

$$
u=e_0-e_2,\qquad v=e_1-e_3.
$$

Advancing takes $u$ to $v$ and $v$ to $-u$. Reflection keeps $u$ and reverses $v$. In the ordered basis $(u,v)$,

$$
R=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad
S=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\qquad (250.3)
$$

The images of $u$ and $v$ give the destination of each pair and the order of its two members. This recovers every position's destination. The representation is faithful. The scalar obstruction proves minimality.

An invariant line would have to be an eigenline of $S$. Its only eigenlines are the two coordinate axes. Since $R$ exchanges those axes, no line is invariant under both. $\square$

### The origin of the additional dimension

Over the complex numbers, $R$ alone has eigenvalues $i$ and $-i$. Either one can distinguish all four powers of $R$. Once $S$ is permitted, it exchanges the two eigenlines. Keeping either line alone loses a required replacement.

The same four positions therefore require one dimension under the cyclic rule and two under the full pair-preserving rule. **The change in dimension follows from a change in what the enclosure permits.**

<!-- page -->

## 250.4. The result for any number of pairs

Let an enclosing comparison admit $m\geq1$ pairs and all reversible replacements preserving their partition. Each pair can reverse independently. Write $F(g)$ for the number of individual positions fixed by $g$ and $P(g)$ for the number of pairs fixed as wholes. A pair can be fixed even when its two members exchange.

**Theorem 250.3.** The minimum dimension of a faithful complex linear representation is $m$. In the representation by the $m$ signed differences, the trace is

$$
\boxed{\operatorname{tr}(g)=F(g)-P(g).}
\qquad (250.4)
$$

**Proof of sufficiency.** Order the two members of each pair and take their difference. A replacement sends each difference to another difference, with a minus sign if the order is reversed. The resulting signed permutation matrix recovers the destination of every member. Changing the initial orientation changes the basis.

**Proof of necessity.** The individual exchanges commute, and each is undone by applying it again. On a complex vector space they admit a common eigenbasis. For one exchange $T$, split each vector into $(x+Tx)/2$ and $(x-Tx)/2$. Every other exchange preserves these two subspaces. Repeat the splitting for the remaining exchanges.

In a common basis of dimension $d$, each combination of exchanges is specified by $d$ signs. There are at most $2^d$ such lists. There are $2^m$ independently permitted combinations. Faithfulness requires $2^m\leq2^d$, hence $m\leq d$. $\square$

**Proof of the trace formula.** A pair sent elsewhere contributes zero to both counts and zero to the diagonal. A fixed pair whose members stay in place contributes $2-1=+1$. A fixed pair whose members exchange contributes $0-1=-1$. These are exactly the diagonal entries. Summing proves (250.4). $\square$

The requirement of independence matters. If the only permitted actions are to leave every pair unchanged or to reverse every pair together, a single sign distinguishes them for every $m$.

The dimension here measures how many linear coordinates must be retained to represent the permitted replacements faithfully. A physical interpretation of those coordinates requires a specified physical comparison.

<!-- page -->

## 250.5. An arithmetic realization of the enclosure

Consider the four roots of $x^4=2$. Choose one root $\alpha$ and a primitive fourth root of unity $i$. Label the four positions by $x_k=\alpha i^k$. Squaring gives

$$
\{\alpha,-\alpha\}\longmapsto\alpha^2,\qquad
\{i\alpha,-i\alpha\}\longmapsto-\alpha^2.
\qquad (250.5)
$$

Thus the two enclosing positions are precisely the roots of $y^2=2$. The map $\pi(x)=x^2$ defines which subordinate alternatives count together. It does so before any prime is selected.

Over the rationals, $x^4-2$ is irreducible by Eisenstein's criterion at 2. Choose the positive real $\alpha$. Adjoining $i$ to the real field $\mathbb Q(\alpha)$ doubles its degree from four to eight. Every automorphism of the splitting field respects squaring. Its action on the four roots determines it completely. All eight permitted replacements therefore occur in this [Galois group](https://www.math.mcgill.ca/goren/GS/Galois_Representations.pdf#page=3).

The discriminant of $x^4-2$ is $-2^{11}$. Thus at every odd prime the four roots remain distinct after reduction, and the splitting field is unramified. The Frobenius permutation on the reduced roots represents the corresponding Galois action up to relabeling.

### The arithmetic operation at a prime

For an odd prime $p$, take the roots in an algebraic closure of the field with $p$ elements. The [Frobenius operation](https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf) sends $x$ to $x^p$. The resulting element is again a root because $2^p=2$ in this field. Write $\alpha^p=\alpha i^{b_p}$. Then

$$
x_k^p=\alpha^p i^{pk}=\alpha i^{b_p+pk},
\qquad
\boxed{g_p(k)=b_p+pk\pmod4.}
\qquad (250.6)
$$

The multiplier is the action already present in Addendum 248. The offset records where the chosen first root goes. The two together specify the replacement.

For $p\equiv1\pmod4$ the offset can be read directly from $\alpha^p/\alpha=2^{(p-1)/4}$. At 17, $2^4\equiv-1$, so each root goes to its opposite. At 73, $2^{18}\equiv1$, so every root stays in place.

A change of labels conjugates the permutation. Its trace, determinant and number of fixed pairs remain unchanged.

**The equation supplies the additional arithmetic information.** The abstract rule for pairing admits eight transformations. It does not assign a particular transformation to 17 or 73. Equation (250.6) makes that assignment up to the choice of labels.

<!-- page -->

## 250.6. Two coefficients from two comparisons

Let $A_p$ be the matrix of $g_p$ on the two signed differences. Let $N_j(p)$ count solutions of $x^j=2$ in the field with $p$ elements. The fixed points of $x\mapsto x^p$ are precisely the elements of that field.

**Theorem 250.4.** For every odd prime $p$, the characteristic polynomial of $A_p$ is

$$
\boxed{\det(XI-A_p)=X^2-\big(N_4(p)-N_2(p)\big)X+\chi_4(p).}
\qquad (250.7)
$$

**Proof.** Equation (250.5) identifies the fixed subordinate positions with the $N_4(p)$ solutions and the fixed pairs with the $N_2(p)$ solutions. Theorem 250.3 gives the trace. Every rotation in (250.3) has determinant $+1$, and every reflection has determinant $-1$. In (250.6) the slope is $+1$ for $p\equiv1\pmod4$ and $-1$ for $p\equiv3\pmod4$. This is $\chi_4(p)$. $\square$

### The count in muscle

In my [*Langmuir* paper](https://doi.org/10.1021/acs.langmuir.2c01622), when all labeled choices of $k$ bound motors from $n$ are admitted, the multiplicity of the occupancy is $W_n(k)=\binom nk$. [Addendum 247](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-247-arithmetic-reciprocity-and-the-compatibility-of-addition-and-multiplication.md) recovered a character from two such counts. At every odd prime index,

$$
\boxed{\det A_p
=\big(W_p(1)\bmod2\big)(-1)^{W_p(2)}.}
\qquad (250.8)
$$

Indeed $W_p(1)=p$ is odd and $W_p(2)=p(p-1)/2$ has the parity of $(p-1)/2$. This establishes the identity at equal arguments. The physical count of available motors and the prime specifying Frobenius have separate meanings.

### The opening example

At 17 the two square roots are 6 and 11. Neither has a square root modulo 17. The two fixed pairs both reverse. At 73 the square roots are 32 and 41. Their subordinate roots are $\{18,55\}$ and $\{25,48\}$, respectively. All four remain fixed.

The determinant is $+1$ in both cases. The traces are $0-2=-2$ and $4-2=+2$. The distinction lost in the product is recovered by comparing the two levels.


<!-- page -->

## 250.7. The same answer in a modular form

The [weight-one modular form 256.1.c.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/256/1/c/a/) has level 256 and character $\chi_4$ on odd integers. Its arithmetic partner is the two-dimensional Artin representation of the splitting field in §250.5. Write $q=e^{2\pi iz}$ for $\operatorname{Im}z>0$. With $\eta$ the Dedekind eta function,

$$
\begin{aligned}
f(z)&=\frac{\eta(16z)^4}{\eta(8z)\eta(32z)}=\sum_{n\geq1}a_nq^n\\
&=q+q^9-2q^{17}-q^{25}-2q^{41}+q^{49}+2q^{73}+\cdots.
\end{aligned}
\qquad (250.9)
$$

**Theorem 250.5.** At every odd prime, $a_p=N_4(p)-N_2(p)$.

**Proof.** Put $E(t)=\prod_{j\geq 1}(1-t^j)$. The [Jacobi product formulas](https://dlmf.nist.gov/20.5) give

$$
\tfrac12\theta_2(0,q^4)=q\frac{E(q^{16})^2}{E(q^8)},\qquad
\theta_4(0,q^{16})=\frac{E(q^{16})^2}{E(q^{32})}.
$$

Their product is the eta quotient in (250.9). Multiplying their [series expansions](https://dlmf.nist.gov/20.2) gives

$$
f(z)=\tfrac12\theta_2(0,q^4)\theta_4(0,q^{16})
=\sum_{\substack{u>0\\u\ {\rm odd}}}\ \sum_{v\in\mathbb Z}
(-1)^v q^{u^2+16v^2}.
\qquad (250.10)
$$

Only exponents congruent to one modulo eight occur. For $p\equiv3,7\pmod8$ the square and fourth-power maps on the cyclic group of nonzero residues have the same image and the same kernel size. For $p\equiv5\pmod8$ the number 2 is a nonsquare. In all three cases the difference of the root counts vanishes.

For $p\equiv1\pmod8$ there is a [unique sum of two squares](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Picksumofsq.pdf) up to signs and order. Its even leg is divisible by four. Write $p=u^2+16v^2$ with $u,v>0$ and $u$ odd. The terms for $v$ and $-v$ give $a_p=2(-1)^v$.

There are two square roots of 2. By the [quartic residue criterion, Theorem 4.33](https://math.uchicago.edu/~may/REU2018/REUPapers/Skenderi.pdf#page=23), there are four fourth roots exactly when $p=x^2+64y^2$. Uniqueness of the two squares makes this equivalent to $v$ even. For even $v$ the difference is $4-2$. For odd $v$ it is $0-2$. In both cases it equals $a_p$. $\square$

The two examples have $17=1^2+16(1)^2$ and $73=3^2+16(2)^2$. The parity of a leg in a sum of squares gives the same sign as the exchange within the two pairs.

<!-- page -->

## 250.8. What the polynomial can distinguish

The [Hecke recurrence](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/256/1/c/a/) for the normalized eigenform in (250.9) gives the local factor at each odd prime,

$$
\frac{1}{1-a_pT+\chi_4(p)T^2}
=\sum_{r\geq0}a_{p^r}T^r.
\qquad (250.11)
$$

In particular $a_{p^2}=a_p^2-\chi_4(p)$. In the scalar case of Addendum 248, complete multiplicativity determined every power from the first value. Here the determinant supplies a second term at each successive power.

### A faithful action can have an incomplete reading

At 3 there are no square roots or fourth roots of 2. Frobenius exchanges the two pairs. At 7 the square roots are 3 and 4 and the fourth roots are 2 and 5. Frobenius keeps both pairs, reversing one and leaving the members of the other in place.

![At 3 the two pairs exchange. At 7 one pair reverses internally. Both operations have trace zero and determinant minus one.](figures/Addendum250/reflections.png)

Both actions have trace zero and determinant $-1$. Their characteristic polynomials agree. So do all successive coefficients in (250.11). Yet no relabeling preserving the pairing turns one operation into the other. The fixed-pair counts differ.

**Proposition 250.6.** The trace, determinant and fixed-pair count together identify the action up to a relabeling preserving the pairing.

**Proof.** Among rotations the trace distinguishes the identity, the half-turn and the two quarter-turns as a pair. A reflection interchanges the quarter-turns by conjugation. Among reflections, the offset in (250.1) is even if both pairs stay fixed and odd if the pairs exchange. Conjugating a reflection by $R$ changes its offset by two. These are exactly the five classes. $\square$

A faithful matrix records the action in a chosen basis. Its characteristic polynomial answers a narrower comparison. The enclosing pair count retains a distinction that is absent from the local polynomial.

<!-- page -->

## 250.9. Every finite comparison can succeed

At each odd prime follow the arithmetic replacement by one half-turn. On the two differences this changes $A_p$ to $-A_p$. The pair destinations and determinant are preserved. The trace changes from $a_p$ to $-a_p$. Substituting $-T$ in (250.11) changes the sign at each odd power and preserves every even power.

**Theorem 250.7.** Every finite set of odd primes admits one genuine quadratic twist realizing all these changed local polynomials. No single two-dimensional continuous complex representation of the absolute Galois group of the rationals with finite image realizes them at all but finitely many primes.

**Proof of finite agreement.** Choose a nonzero nonsquare at each selected prime. Such a residue exists because each nonzero square has two roots. The Chinese remainder theorem gives a single positive integer $d$ with all these residues.

At each selected prime the quadratic character associated with $\sqrt d$ is $-1$. Indeed the prime does not divide $d$ and Frobenius exchanges the two roots of $X^2-d$. Multiplying each Galois matrix by this character gives one representation realizing the changed action at every selected prime. Its local factors therefore agree through every power of those primes. $\square$

For example, take $d=5$. At 17 and 73, the number 5 is a nonsquare. This twist reverses both traces. At 41, $13^2\equiv5$, so it leaves the trace $-2$ unchanged. A different twist can pass all three tests.

**Proof of global failure.** Suppose there were a single such representation. The original representation and the proposed one both factor through finite Galois extensions. Form the smallest field containing those two extensions.

By the [Chebotarev density theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf#page=6), infinitely many primes split completely in that common field. At each such prime the two matrices are both the identity. Each has trace $+2$. The changed prescription demands $-2$. Removing a finite set of exceptional primes leaves this contradiction intact. $\square$

By the [Deligne–Serre theorem](https://arxiv.org/pdf/1301.0712#page=1), a normalized holomorphic cuspidal newform of weight one would supply just such a finite-image representation. Thus no one newform of that kind supplies the changed prime coefficients either.

We permitted the quadratic twist to depend on the finite comparison. A common arithmetic origin requires the same object to work across all comparisons. The changed prescription fails that requirement before any physical occupancy is considered.

<!-- page -->

## 250.10. The enclosing origin of dimension

There is a useful converse when the enclosing comparison restricts the family of candidates.

**Proposition 250.8.** For a fixed finite family of candidate descriptions, one candidate succeeds on every test if and only if every finite set of tests admits a single successful candidate from that family.

**Proof.** A global candidate works on every finite selection. Conversely, if each candidate fails somewhere, choose one failed test for each. The resulting finite selection defeats the whole family. $\square$

Even two possible answers, agreement or reversal, can require an unbounded family of candidates. In §250.9 the enlargement occurs in the choice of compatible arithmetic descriptions. The size of the local answer set stays fixed.

### Independent calculations

We calculated the coefficients three ways. The first counted roots in the prime fields, used (250.11) at prime powers and multiplied at relatively prime indices. The second expanded the eta quotient (250.9) as an integer power series. The third summed the signed contributions in (250.10) directly. Each calculation used only its own inputs.

Across the first **10,000 odd primes**, through 104,743, the trace was $-2$ at 1,249 primes, zero at 7,514 and $+2$ at 1,237. All three calculations agreed at all **52,372 odd indices** in this range, including 1. These are finite checks of the formulas. The argument covering all odd primes is in §250.7.

### The R²D result

In Addendum 248, a larger enclosure prevented a scalar harmonic from preserving the distinction between a replacement and its inverse. Here the same enlargement determines what must be retained together. **If each of $m$ pairs can reverse independently, preserving all those distinctions requires at least $m$ linear dimensions. For the complete pair-preserving action, $m$ suffice.**

For the quartic example, the sign recovered from the two motor multiplicities survives as the determinant. The difference between the two levels of fixed counts supplies the trace. Together they give the local polynomial of an established case of Langlands reciprocity.

In the paired system the permitted exchanges determine the minimum dimension. The arithmetic equation assigns those exchanges to primes. The equality with a modular form uses further arithmetic. Section 250.9 shows why this distinction matters. A prescription can pass every finite test and still fail to supply a single finite-image Galois representation for comparison with an automorphic form.

**Verification.** The accompanying guide maps the Lean proofs to the results above and lists the classical inputs. The source archive includes the independent calculations and their output.

[Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum250/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum250/THEOREMS.md) · [Lean sources and verification records](https://github.com/r2dscience/r2d-lean/blob/main/Addendum250/README.md) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addendum250/R2D-Addendum-250.pdf)
