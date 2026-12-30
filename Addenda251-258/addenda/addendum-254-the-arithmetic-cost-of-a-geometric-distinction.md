---
r2d_id: "addendum-254"
title: "R²D Addendum 254 — The Arithmetic Cost of a Geometric Distinction"
subtitle: "One doubling, many replacements and the resolution needed to separate two readings"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 254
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

Require a pair of whole numbers to satisfy $y=2x$. Now read the pair in reverse and require $x=2y$. Over the rationals the two readings intersect only at zero. Modulo three they agree on all three inputs. Modulo nine they still agree on three inputs. The enclosure has acquired six additional opportunities to distinguish them.

How much arithmetic resolution must a geometric distinction command? We can make the cost per coordinate arbitrarily small while keeping the geometric distance at its maximum. The construction preserves a single doubling per complete return. It changes how many replacements complete that return.

![Each completed return contains one doubling. The cost per position is shown relative to the one-position cycle.](figures/Addenda251-258/254-cycle.png)

## 254.1 What counts together

Let $D=3^n$, with $n$ a nonnegative integer. At the chosen boundary there are two blocks of $D$ positions each. Define

$$
T_D(u_0,\ldots,u_{D-1})=(2u_{D-1},u_0,\ldots,u_{D-2}).
$$

For $D=1$ this means $T_1u=2u$. A full tour gives $T_D^D=2I$. The two classifications are the zero fibers of $y-T_Dx$ and $x-T_Dy$. Their multiplicities are the sizes of the corresponding graphs

$$
X_D=\{(u,T_Du)\},\qquad Y_D=\{(T_Du,u)\}.
$$

The enclosure specifies which two blocks must satisfy one relation. Within that condition either graph admits $m^D$ pairs modulo $m$. The two marginal counts therefore agree at every modulus. To distinguish the readings we need the **joint** count.

**Theorem 254.1.** The common pairs are in bijection with the solutions of $3a=0$. In particular their number modulo $m\ge 1$ is $\gcd(3,m)$, independently of $n$.

*Proof.* At position zero let the two entries be $a,b$. At each successive position the two equations force the entries to exchange places. There are $D-1$ such exchanges before the last position. This number is even, so the last entries are again $a,b$. Closing the cycle gives $a=2b$ and $b=2a$. Thus $3a=0$, and each allowed $a$ determines one entire record. For representatives $0\le a<m$, the possibilities are $3a=0,m,2m$. The latter two occur exactly when $3$ divides $m$. This also proves the statement for one position. $\square$

For example, at modulus six the initial pairs are $(0,0),(2,4),(4,2)$. The joint count of three persists as the cycle grows. The number of positions over which the enclosure tests that count changes.

## 254.2 Geometry, overlap and depth

For a subgroup $U$ of the ambient residue group $\Omega=(\mathbb Z/m\mathbb Z)^{2D}$ with $m>1$, use normalized rank $r(U)=\log|U|/\log|\Omega|$. The kernel of addition on $U\times V$ consists of the pairs $(a,-a)$ with $a\in U\cap V$. Counting fibers gives

$$
d(U,V)=r(U+V)-r(U\cap V)
       =r(U)+r(V)-2r(U\cap V).
$$

Over $\mathbb Q$ take dimension divided by $2D$. Both graph ranks are $1/2$ and their common rank is zero by the same recurrence. Their generic distance is exactly one. At modulus $m$ the distance is

$$
d_m=1-\frac{\log\gcd(3,m)}{D\log m}.
$$

Define the depth of an ordinary prime-power test $p^j$ to be $j\log p$. Weight the excess intersection rank over the generic intersection by that depth, take the supremum over $j\ge1$ separately at each prime, and add the results. In this example the cost is

$$
\mathcal C_D=\sum_p \sup_{j\ge1}
  (j\log p)\,\frac{1-d_{p^j}}2
  =\frac{\log 3}{2D}.
$$

Only the prime three contributes. The full comparison index $\exp(2D\mathcal C_D)$ remains three. The cost measures how much common arithmetic behavior the two distinct classifications retain per ambient coordinate. It has no units of physical energy.

Compare $X_D$ also to the horizontal axis. The equation $T_Du=0$ forces every input except the last to vanish and requires twice the last to vanish. The corresponding stabilized index is two. Exchanging the axes gives the same result for $Y_D$. We have already encountered two different costs for the same geometric distance.

## 254.3 The least height in a specified family

Height needs an explicit family of comparisons. At each stage take zero, the full space, the axes and the two graphs. Require nonnegative heights, zero on the axes and endpoints, and $\mathcal C(U,V)\le h(U)+h(V)$ for every pair, with excess always measured above the generic intersection. The least assignment gives

$$
h(X_D)=h(Y_D)=\frac{\log 2}{2D}.
$$

Indeed the axis tests force these bounds. The other axis for each graph has index one, and the cross comparison costs at most the combined height since $3\le 2^2$. Equal and nested pairs have zero excess.

The same assignment works simultaneously on a larger family. For $r=a/D\in\mathbb Z[1/3]$ take the line $L_r$ represented by the block column $(T_D^{a_-},T_D^{a_+})^{\mathsf T}$, where $a_\pm=\max(\pm a,0)$. Compare any finite list at a common denominator. Three applications of $T_{3D}$ act on positions in the three residue classes modulo three as three copies of $T_D$. Consequently rewriting $a/D$ as $3a/(3D)$ makes three copies of the same comparison.

For $a<b$ put $g=\gcd(b-a,D)$ and $s=a_++b_-$. The absolute determinant of the joined graph bases is

$$
M=2^s\left(2^{(b-a)/g}-1\right)^g.
$$

To see this, eliminate the commuting blocks to obtain the absolute determinant of $T_D^s(T_D^{b-a}-I)$. The step $b-a$ has $g$ cycles, each accumulating $(b-a)/g$ doublings. On each cycle the determinant of identity minus the weighted shift is one minus the product of its weights, by expansion along the cycle. The formula follows. In particular distinct lines meet only at zero over $\mathbb Q$.

Each graph projects bijectively onto one block. The kernel of the difference of the two column maps counts exactly the common pairs. In integer Smith normal form a diagonal entry with $p$-valuation $e$ contributes $p^{\min(e,j)}$ solutions modulo $p^j$. Thus the cost is $(\log M)/(2D)$. Refinement cubes the determinant and triples the denominator. Since $s+b-a\le |a|+|b|$, the axis bounds again suffice. The pointwise least height is $h(L_r)=|r|\log 2/2$.

The map $L_r\mapsto L_{r/3}$ fixes the axes and preserves all generic ranks, meets and joins in this family. It divides heights by three. It follows that these geometric data alone cannot recover the normalization. A larger comparison family can impose another lower bound. Including the graph of $-T_D$ and requiring equal heights under sign reversal gives index $|\det(2T_D)|=2^{D+1}$ against $X_D$. This forces height at least $(D+1)\log 2/(4D)$ for each.

## 254.4 How much depth recovers half the distinction?

Ordinary powers of three leave gaps between test depths. A refinement of the integer model supplies intermediate tests. Let $P_D=T_D^2-I$ and $A_D=\mathbb Z^D$. The determinant calculation gives $[A_D:P_D A_D]=3$.

**Lemma 254.2.** We have $P_D^D A_D=3A_D$. On the refined domain, three copies of $P_D^j A_D$ identify with $P_{3D}^{3j} A_{3D}$.

*Proof.* Modulo three, raising commuting terms to the $3^n$-th power gives $P_D^D\equiv T_D^{2D}-I=3I\equiv0$. Both subgroups have index $3^D$. For $U=T_{3D}$ and $Q=U^2-I$, the three old copies act by

$$
U^6-I=Q^3+3Q^2+3Q.
$$

Since $3A_{3D}=Q^{3D} A_{3D}$, the image is contained in $Q^3 A_{3D}$. Both indices are $27$. Commutation gives the equality for every power by induction. $\square$

The quotient $A_D/P_D^j A_D$ has $3^j$ elements. Choose three representatives for reduction modulo $P_D$, including zero. Subtraction of the chosen representative followed by division by the injective $P_D$ recovers $j$ digits successively. Multiplication by $P_D^r$ shifts the digits $r$ places. Exactly $3^{\min(j,r)}$ strings map to zero. This description concerns digit strings and the shift. Addition in the quotient can carry between digits.

Now retain the **old** operation on $r=3^m$ copies at the refined size $Dr$. For the old step $S=T_{Dr}^r$, the operator $S^2-I$ has the same kernel on the level-$j$ quotient as $P_{Dr}^r$. Indeed the two operators have equal image lattices by the lemma. They differ by a unimodular factor commuting with $P_{Dr}$, as seen by dividing the operators over $\mathbb Q$. The normalized depth is $\Delta=j\log 3/(Dr)$. It agrees with the ordinary depth at $j=Dr$ and is unchanged when both $j$ and $r$ triple. The fraction of distance recovered is

$$
1-\frac{\min(j,r)}{j}
 =\left(1-\frac{\log 3}{D\Delta}\right)_+,
 \qquad x_+=\max(x,0).
$$

These depths are dense in the positive half-line. The formula gives their unique continuous extension $d_D(\Delta)$. Maximizing $\Delta(1-d_D(\Delta))/2$ again gives $\mathcal C_D$. Half of the full separation first appears at $\tau_{1/2}=2\log 3/D$.

| Positions | Distance at depth $\log 3$ | Half-recovery depth in units of $\log 3$ |
|---|---|---|
| $1$ | $0$ | $2$ |
| $3$ | $2/3$ | $2/3$ |
| $9$ | $8/9$ | $2/9$ |
| $27$ | $26/27$ | $2/27$ |

![Left, the fraction of geometric distance recovered at one arithmetic depth. Right, the curves coincide when depth is measured per replacement interval.](figures/Addenda251-258/254-depth.png)

For each fixed $\Delta>0$, the distance tends to one as $n$ grows. At each fixed $n$, every sufficiently shallow test gives zero. In particular

$$
\lim_{\Delta\downarrow0}\lim_{n\to\infty}d_{3^n}(\Delta)=1,\qquad
\lim_{n\to\infty}\lim_{\Delta\downarrow0}d_{3^n}(\Delta)=0.
$$

Expressing the old step with three times as many coordinates preserves its entire profile. Reading a single new step divides the cost by three. The difference is which operation now counts as one replacement.

## 254.5 The comparison in the proposed absolute geometry

A separate implication explains why this behavior matters beyond the integer example. Suppose a nonconstant family $A(t)$ carries a translation action by isometries fixing every zero-height cut. Assume $0\le h(A(t))\le Ce^t$. For a fixed prime $p$ compare $A(t)$ and $A(t+\log p)$. Denote their generic distance by $d$ and their nondecreasing distance at depth $v>0$ by $d_v(t)$. For some $c>0$ and all $t$, suppose the comparison and congruence bounds take the form

$$
0\le \mathcal C_p(t)=\sup_{v>0}\frac v2(d-d_v(t))
 \le h(A(t))+h(A(t+\log p)),\qquad
d_{ce^t}(t)\le d/4.
$$

These are explicit inputs for this implication. The congruence describes a prime at which the local reading identifies much of the pair at that scale.

Every member has positive height, since a neutral member would be fixed by all translations. The distance $d$ is independent of $t$ and positive. Otherwise the family would repeat with period $\log p$, contradicting the height bound at arbitrarily negative parameters. Substitution now gives

$$
\frac{3cd}{8}e^t\le\mathcal C_p(t)\le C(1+p)e^t,\qquad
ce^t\le\tau_{1/2}(t)\le\frac{4C(1+p)}d e^t.
$$

For the second inequality take the infimum of depths recovering at least $d/2$. The first bound controls the loss of distance at every positive depth. Thus geometric distinction survives while the necessary arithmetic depth tends to zero. This implication leaves open the identification of the integer cycle with an object of the proposed absolute theory.

## 254.6 Proof scope and sources

The Lean module `R2D.Addendum254` proves the exchange recurrence and integral intersection, enumerates the common pairs for every positive modulus in `intersection_count`, and proves the prime-power specialization. `fractional_kernel` counts shifted digit strings for arbitrary lengths and shifts. `depth_from_digits` connects the shift count to the distance formula. `cost_optimum` and `cost_vanishes` prove the maximum and its normalized decay. `half_recovery`, `scale_covariance`, `fixed_depth_recovers` and `fixed_stage_blind` check the profile at rational depth in units of $\log 3$, using integer inequalities with denominators cleared. The fixed-depth estimate gives loss below $1/N$ when $n\ge Nv$ for depth $u/v$ in these units and positive integers $N,u,v$.

The graph determinant and lattice arguments, the identification of the digit test, continuous extension, logarithmic normalization and the conditional implication in §254.5 are proved in the text. The reference to the proposed theory concerns its hypotheses.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458).
- R²D research note, *The Arithmetic Cost of a Geometric Distinction*, §§01–08, including the derivation of local comparison bounds under the additional sheaf and place hypotheses.
- Absolute shtuka specification, [theta family and action](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L11768-L11783). The proposed flow supplies the setting for the last comparison.

[Lean source for Addendum 254](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum254.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-254.pdf)
