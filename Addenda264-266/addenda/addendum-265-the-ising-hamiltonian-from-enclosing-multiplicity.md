---
r2d_id: "addendum-265"
title: "R²D Addendum 265 — The Ising Hamiltonian from Enclosing Multiplicity"
subtitle: "A count of compatible replacements before energy"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 265
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2027-01-01"
promotion_basis: "explicit_author_authorization_2027-01-01"
date: "2027-01-01"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · January 1, 2027

**Status** Research addendum · Author-approved for canon publication

## Abstract

I can tell whether two marks prefer to occur together by counting the ways the enclosing comparison can be completed. I need a specification of the marks, their permitted comparisons and what counts as one completion. An energy scale can be assigned afterward.

For positive binary completion counts, I give a necessary and sufficient test for the nearest-neighbor Ising form on a specified simple cubic lattice. The finite proof works on any graph without triangles. The uniform cubic case yields the dimensionless Hamiltonian up to an additive constant. The argument also identifies the information lost when every replacement preserves the total number of marks.

## 265.1 The same six arrangements

Take the four places of [Addendum 263](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-263-geometry-before-observation.md#L123-L151) as a square in the simple cubic lattice. Mark two corners. Fix every exterior site unmarked. Each marked corner has six incident bonds. Two adjacent marks share one bond. They have ten bonds to the unmarked exterior of the marked set. Diagonally opposite marks have twelve.

| Number on left | Adjacent | Diagonal | Total | Relative weight |
|:---|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | $y^5$ |
| 1 | 2 | 2 | 4 | $2y^5+2y^6$ |
| 2 | 1 | 0 | 1 | $y^5$ |

The last column assigns a marker $y$ per two crossing bonds. The common factor belonging to the two marks cancels. At $y=1$ the three counts are $1,4,1$. With each completion sampled equally, the conditional fraction with one on the left becomes $(1+y)/(2+y)$.

All six visible arrangements persist. What changes is how many ways each arrangement can be realized relative to the others. We now derive when one marker for boundary and one for occupancy suffice.

## 265.2 Recovering the pair law

Let $G=(V,E)$ be a finite simple undirected graph without triangles. Let $S\subseteq V$ mark the sites reading 1. Its compatible count $W(S)>0$ depends only on the completed reading. Write $S+i=S\cup\{i\}$ for $i\notin S$. Define, with $i,j$ distinct and absent,

$$
R_i(S)=\frac{W(S+i)}{W(S)},\qquad
C_{ij}(S)=\frac{R_i(S+j)}{R_i(S)}.
\tag{265.1}
$$

Addendum 264 establishes the symmetry of $C_{ij}$. We call the count local on $G$ when $C_{ij}(S)=1$ on every nonedge in every background. The geometry is supplied here. Its adequacy is tested against the counts.

**Theorem 265.1.** Locality on $G$ is equivalent to

$$
\frac{W(S)}{W(\emptyset)}
=\prod_{i\in S}a_i
\prod_{\{i,j\}\in E,\ i,j\in S}b_{ij},
\quad
a_i=R_i(\emptyset),\quad b_{ij}=C_{ij}(\emptyset).
\tag{265.2}
$$

**Proof.** Consider an edge $ij$ and any third site $k$. If $k$ is a nonneighbor of $i$, adding it changes neither $R_i(S)$ nor $R_i(S+j)$. If $k$ neighbors $i$, it cannot neighbor $j$ because there is no triangle. Use $C_{ji}$ instead. Thus each edge ratio is constant across backgrounds.

Start at the empty reading and add the members of $S$ in any order. At the addition of $i$ its initial ratio $a_i$ is multiplied by $b_{ij}$ for every already marked neighbor $j$. Each internal edge enters once, when its second endpoint is added. The successive count ratios telescope. Conversely, in (265.2) all factors cancel from (265.1) except the edge factor when it exists. The empty, singleton and pair counts fix the indicated normalization and factors. $\square$

### Why the triangle condition matters

On a triangle assign weight six to the fully marked pattern and one to every other pattern. Every pair is an edge, so the nonedge test is vacuous. Yet each edge ratio changes from one to six when the third site is marked. The count realizes the three-way permission of §264.4. A triangle-free graph excludes precisely this way for a third site to participate in the same pair test.

The factorization in (265.2) is a binary case of [Hammersley–Clifford factorization](https://www.stats.ox.ac.uk/~evans/gms/_book/ug.html). The R²D application starts with what the enclosing boundary admits as one complete realization. Normalizing those counts as probabilities is unnecessary for the proof.

## 265.3 What a conserved total leaves undetermined

A mark can be moved along an edge while keeping the total fixed. Does knowing the ratio for every such replacement determine the relative count for adding a mark?

Let $A(S)>0$ have form (265.2) on a connected graph with at least one nonedge. Suppose all exchanges along edges give the same ratios for $W$ and $A$. Any two sets of $k$ marks are linked by such exchanges. Indeed, adjacent transpositions along paths generate every permutation of the sites. A swap of identical bits can be omitted. The quotient is constant at each total, so

$$
W(S)=A(S)G(k),\qquad k=|S|.
\tag{265.3}
$$

No single exchange determines how $G$ changes from one total to the next.

### A second record supplies the missing comparison

Take one nonedge $ij$ and choose any $k$-mark background $S$ excluding both sites. Compare two ordered records before and after transferring one mark. Each site has the same total across the two records.

| Reading | Record one | Record two | Totals |
|:---|:---|:---|:---|
| Before | $S$ | $S+i+j$ | $k,\ k+2$ |
| After | $S+i$ | $S+j$ | $k+1,\ k+1$ |

**Proposition 265.2.** Under (265.3), equality of the two products of counts for one such test at each $k=0,\ldots,|V|-2$ is equivalent to $G(k)=G(0)c^k$ for some $c>0$.

**Proof.** The factors of $A$ cancel on a nonedge. The remaining equality $G(k)G(k+2)=G(k+1)^2$ equates consecutive ratios. Iterating gives the formula, which also implies every displayed equality. $\square$

A geometric factor changes the uniform site weight. If both $W$ and $A$ are invariant under interchanging marked and unmarked sites, $G(0)=G(|V|)$ forces $c=1$. The shared choice in §264.2 gives the factor $1+2^k$. It survives every fixed-total comparison and fails this test already at $k=0$, since $2\cdot5\ne3^2$.

### What persists across scales

When an enclosing comparison retains only the total $k$, it cannot tell where the marks are. When a replacement keeps that total fixed, it cannot test the relative weight of different totals. The second record makes that comparison possible without changing the combined total. This is the role of the additional enclosure in the proof.

## 265.4 Recovering the Hamiltonian

Take the periodic simple cubic lattice of side $L\ge4$ with $N=L^3$ sites and $3N$ bonds. Assume locality as in §265.2 and invariance under translations and cubic symmetries. All $a_i$ have one value $a$ and all $b_{ij}$ one value $b$. Write $m=|S|$, $e$ for its internal edges and $B$ for bonds with just one marked end.

Counting the six incidences at each marked site gives $6m=2e+B$. The half-boundary $p=B/2=3m-e$ is a nonnegative integer. Consequently

$$
\frac{W(S)}{W(\emptyset)}
=a^m b^e=t^m y^p,\qquad t=ab^3,\quad y=b^{-1}.
\tag{265.4}
$$

An added mark with $k$ marked neighbors changes $p$ by $3-k$. Its replacement multiplier is $ab^k$. Each additional marked neighbor multiplies that ratio by the same $b$. This is a direct count test for the uniform law.

### The energy representation

Give each marked site spin $-1$ and every unmarked site spin $+1$. Then $\sum_i\sigma_i=N-2m$ and $\sum_{\langle i,j\rangle}\sigma_i\sigma_j=3N-2B$, with each bond counted once. Substituting in the logarithm of (265.4) gives

$$
\ln W(S)=C+K\sum_{\langle i,j\rangle}\sigma_i\sigma_j
+h\sum_i\sigma_i,\qquad K=\frac{\ln b}{4},\quad h=-\frac{\ln t}{2}.
\tag{265.5}
$$

For the conventional Gibbs reading $W(S)\propto\exp[-\mathcal H(S)/(k_B T)]$, the Hamiltonian is

$$
\mathcal H(S)=\mathcal H_0-J\sum_{\langle i,j\rangle}\sigma_i\sigma_j
-H\sum_i\sigma_i,\qquad J=k_B T K,\quad H=k_B T h.
\tag{265.6}
$$

Here $H$ is the field energy per spin. The count fixes dimensionless ratios. A physical calibration supplies energy units. The condition $b>1$ selects ferromagnetic preference. If $b=1$, the site weights alone determine the ratios. The boundary marker in the opening table is now identified.

> In the square of §265.1, moving one mark from a diagonal to an adjacent position removes two crossing bonds. The relative count changes by a factor of $y^{-1}=b$. A single comparison at fixed total therefore reads off the coupling $K=\tfrac14\ln b$. To read the field $h$ one also needs a comparison across totals.

## 265.5 What the derivation requires

For integer counts the recovered ratios are positive rationals. Conversely let $a=A/B_0$ and $b=C_1/D$ with positive integers. Give each marked site $A$ labels and each unmarked site $B_0$. Give each internal marked edge $C_1$ labels and all other edges $D$. Admit every joint selection of labels once at fixed $S$. Its total is

$$
B_0^N D^{3N}a^m b^e.
\tag{265.7}
$$

This is one finite realization of the ratios. The enclosing rule specifies the allowed joint labels. Real positive parameters extend the representation by continuity or as weights. Equal sampling of completions is a further physical assumption when predicting frequencies.

### Why specify the comparisons?

On the same periodic cubic lattice of side at least five, let each elementary square admit two labels for an even number of marked corners and one label otherwise. Admit all joint choices independently. Two triples of marks give the following counts.

| Arrangement | $m$ | $e$ | $B$ | Squares of odd parity |
|:---|---:|---:|---:|---:|
| Three in a straight line | 3 | 2 | 14 | 20 |
| Three forming a right angle | 3 | 2 | 14 | 22 |

Each site lies in twelve squares. Each adjacent pair shares four. The straight triple gives $36-16=20$ odd squares. In the right angle the diagonal pair shares one more square and all three share that square. Correcting the count gives $36-16-2+4=22$. The straight triple has four times as many completions. These counts violate (265.4) although the two occupancy and boundary totals agree.

**The R²D priority claim.** Once the enclosing comparison gives uniform nearest-neighbor dependence, its Ising Hamiltonian follows from the ratios of compatible multiplicities. Recursive replacement alone admits other comparisons. Addendum 266 examines the arithmetic of the sum over the compatible Ising weights.

### Formal verification

R2D.A265 proves both directions of the finite count theorem, incidence counting, the boundary form and the spin identities. Given connectivity at each total, R2D.Exchange proves (265.3) and clears the common denominator. R2D.A264 proves the integer recurrence in Proposition 265.2. R2D.Energy proves the logarithmic identity for any additive scale on positive ratios obeying the stated laws. The physical calibration is separate. The supplementary program checks the two triples and the six arrangements.

[Lean companion](https://github.com/r2dscience/r2d-lean/tree/main/Addenda264-266) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/THEOREMS.md) · [Axiom audit](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/verification/axioms.log)
