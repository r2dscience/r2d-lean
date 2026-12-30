---
r2d_id: "addendum-256"
title: "R²D Addendum 256 — What Forces Equal Replacement Intervals?"
subtitle: "The test of one repeated reference across all enclosing scales"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 256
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

One position can carry the mark 0, 1 or 2. The enclosure admits a completed record whenever the sum of its marks is even. One position can close in two ways, 0 and 2. If two positions must close separately, the complete records are

$$
00,\quad 02,\quad 20,\quad 22.
$$

If the two positions close together, the same rule admits a fifth record, $11$. All four earlier distinctions survive. We can exchange the positions, reverse the exchange and repeat the experiment with any number of positions. Yet two binary answers cannot distinguish the five completed records.

The question for R²D is how much of the enlarged count the earlier comparisons can recover. Under the order and composition hypotheses below, **the survival of local distinctions together with full recovery along one repeated reference forces equal intervals throughout the family.** The reference need never visit most of the intervals it certifies.

![Joint closure admits 11 in addition to the four separately closed records. The local distinctions survive.](figures/Addenda251-258/256-parity.png)

## 256.1 What is an interval?

Consider an infinite family of positive replacements with commutative, associative composition and identity $1$. Assume a strict total order with $1$ least, finitely many predecessors for each member, and strict order preserved by multiplication by any member. These assumptions describe the comparisons available in this enclosure. Addendum 257 gives a way to test the order.

Count the replacements up through $U$ and call the result $N(U)$. Every finite initial segment contains all smaller ranks and their sizes are unbounded. Thus each positive rank $j$ occurs once. Write $V_j$ for the member of rank $j$. Adjoin a formal endpoint $V_0=0$ with $U0=0$ and $N(0)=0$. It marks the beginning of a count.

For $u=N(U)$ define

$$
f_U(j)=N(UV_j), \qquad d_U(j)=f_U(j)-f_U(j-1) \quad (j\ge1).
$$

The interval $(UV_{j-1},UV_j]$ has $d_U(j)$ distinguishable positions. The first interval has $u$ positions. Requiring every interval for this $U$ to have that size is equivalent, by summation and differencing, to

$$
N(UV)=N(U)N(V) \qquad\text{for every } V.
$$

Does composition of returns act as ordinary multiplication of ranks? To assume that a record of $j$ returns already consists of $j$ equally sized intervals would settle the question in the definition.

We distinguish three requirements.

- **Separation.** Distinct returns remain distinct after a common replacement. Strict order preservation ensures this.
- **Local survival.** The first interval admits an injection into each subsequent interval for the same $U$. Equivalently, $d_U(j)\ge u$ for all $U,j$.
- **Recovery.** A report assembled from the answers at individual stages can distinguish all completed outcomes of the joint record.

Local survival permits extra distinctions at the enclosing scale. Recovery limits how many can be present.

## 256.2 The fifth outcome persists under recursion

Take the positive odd integers in the usual order as replacements, with composition by multiplication. Then $N(a)=(a+1)/2$. Put $u=N(a)$ and $v=N(b)$. Direct multiplication gives

$$
N(ab)=uv+(u-1)(v-1).
$$

The first interval has size $u$. Each later interval has size $2u-1$. Every interval satisfies local survival. For $a=3$ the intervals ending at 3 and 9 have two and three positions respectively.

The opening experiment realizes this order. Read the positions $1,3,5,7,9$ by writing the position minus one in two ternary digits. In order they give $00,02,11,20,22$. At any depth, powers of three are odd, so the parity of a digit sum agrees with the parity of the integer represented. The admitted words of length $k$ therefore number $(3^k+1)/2$. Separate closure gives $2^k$.

![Each row counts the admitted records under the same parity rule. Joint closure changes their growth rate.](figures/Addenda251-258/256-growth.png)

For odd radices $a,b$, separately completed positions $r\le a$ and $s\le b$ embed in the joint record at $(s-1)a+r$. Division of this position minus one by $a$ recovers both positions. Joining a third record at $t$ gives $(t-1)ab+(s-1)a+r$ in either grouping. All separate histories survive every subsequent join.

Even a fixed reciprocal comparison can separate histories here. Apply opposite factors to $(1,3)$, producing $(q,3/q)$ for a quotient of odd positives. Accept if the larger reading is less than three times the smaller. This is exactly $1<q<3$. For any two distinct factors $a,b$ after a common history $h$, the further successful trials lie in different intervals

$$
(1/(ha),3/(ha)),\qquad (1/(hb),3/(hb)).
$$

Their difference in at least one direction contains an open interval. Quotients of odds are dense, since the nearest odd numerator for a large odd denominator gives error at most the reciprocal of that denominator. A further trial therefore distinguishes the histories. The fifth outcome survives this stronger test as well.

## 256.3 How one extra position reaches every reference

**Theorem 256.1.** Assume local survival. Fix any $T>1$ and put $t=N(T)$. The following conditions are equivalent.

1. Every interval has the size of its first interval.
2. $N(T^k)=t^k$ at arbitrarily large depths $k$.
3. $\liminf_{k\to\infty} N(T^k)^{1/k}=t$.

**Proof.** Define the excess at a join by

$$
E(U,V)=N(UV)-uv=\sum_{j=1}^{v}(d_U(j)-u),
\qquad u=N(U),\quad v=N(V).
$$

Each summand is nonnegative. Hence $E$ increases weakly with $V$. Commutativity gives the same result for $U$. Also $N(UV)\ge uv$, so $N(T^p)\ge t^p$ at every depth.

Suppose the $j$th interval of $U$ has $e>0$ extra positions. Then $E(U,V_j)\ge e$. Choose $p,q$ with $t^p\ge u$ and $t^q\ge j$. Both arguments can be enlarged to powers of $T$. Writing $m=p+q$ gives

$$
N(T^m)=N(T^p)N(T^q)+E(T^p,T^q)\ge t^m+e.
$$

A surplus requires $m>0$. Write $k=m\ell+r$, $0\le r<m$. Repeat the length-$m$ comparison as one block. The product lower bound gives

$$
N(T^k)\ \ge\ (t^m+e)^\ell t^r.
$$

Taking $k$th roots yields a lower limit at least $(t^m+e)^{1/m}>t$. Condition 3 therefore excludes every surplus. Local survival excludes a deficit. Condition 1 gives condition 2 by multiplication, and the universal lower bound makes condition 2 imply condition 3. $\square$

An injective report with $k$ answers from a $t$-element alphabet and $b_k$ extra binary positions has capacity at most $t^k2^{b_k}$. If $b_k/k\to0$ along arbitrarily large successful depths, the theorem still applies. A single surplus anywhere would require a positive asymptotic number of extra bits per stage.

## 256.4 A binary test and its finite reach

Take $B=V_2$. At each depth ask whether a permutation of all outcomes through $B^{k+1}$ can exchange the two complete blocks

$$
(0,B^k],\qquad (B^k,B^{k+1}].
$$

Equal cardinalities are necessary and sufficient for such a permutation. Pair the ordered members of the two lists and transpose each pair. A prescribed physical symmetry may have additional requirements.

Writing $a_k=N(B^k)$, the test gives $a_{k+1}=2a_k$ and $a_0=1$. Thus $a_k=2^k$. Under local survival, Theorem 256.1 applies to every interval. Conversely, equal intervals give exactly these exchanges. Swapping the two digits in the opening experiment leaves $11$ fixed. It cannot exchange a block of two with a block of three.

**Finite certificate.** A single equality $N(T^k)=t^k$ certifies $d_U(j)=u$ whenever $u\le t^p$, $j\le t^q$ and $p+q\le k$. A surplus would already have appeared at $p+q$ and persisted through the remaining factors. In particular, a binary count of 256 at depth eight certifies all $u,j\le16$.

There is no universal finite stopping depth. For $K=2^r$, $r\ge1$, take

$$
M_K=\{1,\ldots,K-1\}\ \cup\ \{\sqrt n:n\in\mathbb N,\ n\ge K^2\}.
$$

Products below $K$ are integers and larger products have integral square. The rank is $x$ through $K$ and $x^2-K^2+K$ thereafter. If $UV\ge K$, the interval from $UV$ to $UV^+$, where $V^+$ is the next return, has size $U^2((V^+)^2-V^2)\ge U^2\ge N(U)$. Below the threshold the factors are integers, $V^+=V+1$, and $N(UV^+)\ge U(V+1)$. The first block is exact. Thus local survival holds. All binary tests through $r$ succeed, yet $N(2K)=3K^2+K$. For $K=8$ the counts begin $1,2,4,8,200$.

## 256.5 A second route using two and three

**Theorem 256.2.** Drop local survival. Suppose that in every background $U$ the first two refined blocks admit an exchange, and the first three admit a cyclic permutation. Then all intervals are equal.

**Proof.** Put $C=V_3$. The two symmetries imply $N(UB)=2N(U)$ and $N(UC)=3N(U)$. Compare $B^j$ with $C^kV$ before and after multiplying by $U$. The order is preserved and reflected, so

$$
\frac{2^j}{3^k}<N(V)
\quad\Longleftrightarrow\quad
\frac{2^j}{3^k}<\frac{N(UV)}{N(U)}.
$$

These probes are dense in the positive reals. Indeed $\alpha=\log 2/\log 3$ is irrational. Among $L+1$ fractional parts of successive multiples of $\alpha$, two belong to the same one of $L$ equal subintervals. Their index difference gives a nonzero step of magnitude less than $1/L$ modulo one in one direction around the circle. Repeating that step from an arbitrarily late starting point approximates any fractional part to within $1/L$. Thus $j\alpha-k$ with $j,k\ge0$ approximates any real number. Exponentiation in base three proves density.

The two quantities tested by all these probes must coincide. Multiplying by $N(U)$ gives the product law. $\square$

Binary exchange alone can fail without survival. Give each positive rank $n$ the displacement $s(n)=i+(n-2^i)/2^i$ on $2^i\le n<2^{i+1}$. The displacements are strictly increasing and closed under addition. Indeed the fractional denominator of a sum divides $2^{i+j}$ and its integer part is at least $i+j$. Compose by adding displacements. Doubling always adds one, yet $s(3)+s(3)=3=s(8)$. The first three widths for rank three are $3,3,2$.

## 256.6 What the enclosing count supplies

For the odd returns two distinct readings survive. A single ternary position closes in two ways. Long jointly closed records have growth rate $\lim_k((3^k+1)/2)^{1/k}=3$. One counts a completed position. The other counts what that position can contribute inside a longer record. They answer different questions about compatibility.

When the interval test succeeds, the predecessor count identifies the positive replacements with the positive integers under multiplication. Quotients then carry positive rational labels. The next question is what scale two enclosing multiplicities can recover from those comparisons.

## 256.7 Formal verification and sources

The Lean module `R2D.Addendum256` uses predecessor ranks, with the lower endpoint at zero. `Scale.uniform_iff_product` proves the equivalence of equal intervals and multiplicativity. `Scale.repeated_excess`, `Scale.certify_interval`, `Scale.one_reference` and `Scale.binary_exchange_iff` prove the repeated-block bound, finite certificate, exact recovery theorem and exchange criterion on counts. `odd_survives`, `odd_failure` and `odd_powers` check the counterexample at arbitrary depth. `Scale.binary_ternary` proves the second route given the arithmetic separation lemma `Scale.PowerCutsSeparate`.

The density argument, limiting conclusions, interpretations of finite bijections and two further examples in §§256.4–5 are proved in the text. The order and composition hypotheses describe the chosen comparison.

The preceding count distinctions appear in [Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458), [Addendum 172, §§2–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-172-what-does-multiplication-preserve.md), [Addendum 204, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md) and [Addendum 225, §§6–9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-225-what-counts-the-returns.md).

[Lean source for Addendum 256](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum256.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-256.pdf)
