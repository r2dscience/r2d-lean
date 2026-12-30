---
r2d_id: "addendum-258"
title: "R²D Addendum 258 — Enclosing Multiplicity and the Absolute Shtuka"
subtitle: "Recovering the enclosing classification from the finite reference flag"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 258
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

A reference divides four positions into two pairs. Which pairs? If all that survives is the number of possibilities in each pair, there is no way to tell. If the reference can still distinguish exchanging two members of a pair from exchanging one member of each pair, the entire classification survives.

**The finite reference used in the proposed absolute shtuka retains exactly this distinction.** For the reference family at a fixed residue level, we prove both directions. The enclosing classification determines the flag under the chart rules. The flag, together with its relabeling action, recovers which realizations count together as One.

![Each block counts as One at its own depth. The eight positions supply four, two and finally one enclosing class.](figures/Addenda251-258/258-tower.png)

## 258.1 What must be prior?

R²D Part I assigns to an enclosing boundary the domain $\Omega$ of compatible realizations and the classification $\pi:\Omega\to I$. The multiplicity of class $i$ is

$$
W_i=|\pi^{-1}(i)|.
$$

The decision that $x$ and $y$ occur in the same fiber precedes the question of how many realizations that fiber contains. A list of the numbers $W_i$ can discard the decision.

Addendum 245 identified an invariant of recursive replacement. The question here is more demanding. Can a particular object used by the proposed absolute shtuka be constructed from the enclosing classification, and does that object faithfully preserve the classification? The reference $\beta$ in the `constantterm/gln` proposal makes this question precise.

In the published definition one first has a coefficient ring. We will temporarily forget its addition and multiplication. We retain a finite domain, an equal-sized partition and the ambient rules for interpreting a chart. This order of construction tests **structural priority**. It makes no claim about historical priority or the necessity of accepting all of R²D to define a shtuka.

## 258.2 From an enclosure to a flag

Let $\pi$ have $K$ classes, each with $W$ positions. Use each of $W$ labels once inside each class. Write $r(x)$ for this label. Each class may be enumerated independently. The two readings together give a bijection

$$
x\longmapsto (r(x),\pi(x)),\qquad \Omega\simeq J\times I .
$$

For a reading $u$, let $q_u$ mean agreement under $u$. In a system $S$ satisfying the proposed chart rules, define

$$
B_S(\pi)=\operatorname{chart}_S((q_r,q_\pi),(-1,0)).
$$

A flag consists of nested cuts. Its coefficient thresholds specify which readings must agree. Its cut thresholds specify which values of a weighted reading are retained. These are two different uses of a real number.

**Proposition 258.1.** Every allowed enumeration $r$ gives the same flag. Renaming the classes also leaves the flag unchanged.

**Proof.** At coefficient threshold $a$ retain the readings of weight at least $a$.

| Threshold | Retained readings | Required agreement |
|---|---|---|
| $a\le -1$ | Both | $x=y$ |
| $-1<a\le 0$ | Class | $\pi(x)=\pi(y)$ |
| $a>0$ | Neither | All pairs agree |

The first row follows from joint injectivity. Only the middle row depends on the partition. The rule `chart_congr` identifies flags with the same agreement relation at every coefficient threshold. This proves the assertion. $\square$

Every $r$ label occurs $K$ times among $KW$ positions. Thus its entropy is $\log W$. In the chart law the weighted score is $-G_r$ with $G_r$ centered Gaussian of variance $\log W$. The cut at $s$ has rank $\Pr(-G_r\ge s)$. The class coordinate has coefficient zero. Nevertheless, changing the class relation can change the flag while leaving every individual cut rank unchanged.

## 258.3 The exact arithmetic specialization

Fix a prime $\ell$, use the coefficient ring $\mathbb Z_\ell$ and write representatives at level $n$ as $0,\ldots,\ell^n-1$. For $0\le t\le n$, set

$$
r_t(x)=x\bmod\ell^t,\qquad
\pi_t(x)=\left\lfloor x/\ell^t\right\rfloor .
$$

The inverse is $x=r+\ell^t q$, with $0\le r<\ell^t$ and $0\le q<\ell^{n-t}$. The high reading therefore has $\ell^{n-t}$ classes of size $\ell^t$. Substitution in `Spaces.β` gives the pointwise identity

$$
\boxed{\beta_{n,t}=B_S(\pi_t).}
$$

For $t>n$ the quotient is constant and the remainder identifies the position, so the flag is the one at $t=n$. The endpoints are instructive. At $t=0$ every class is a singleton. At $t=n$ the entire domain counts as One.

The relation between successive domains is $\pi_{t+1}(x)=\lfloor\pi_t(x)/\ell\rfloor$. A class that was one count at $t$ is one among $\ell$ alternatives enclosed at $t+1$. The common position labels compare the readings. R²D does not require the same subordinate identity to persist through the change of boundary.

## 258.4 Recovering the enclosing relation

Let $\tau_{xy}$ exchange just $x$ and $y$, and write $\sigma B$ for transport of a flag by a permutation. First isolate the finite part of the argument.

**Theorem 258.2.** Let $B$ be a flag on a finite rectangle $I\times J$. Assume that every permutation preserving the partition into rows fixes $B$, including permutations of whole rows. Assume also that some permutation changes $B$. Then

$$
x_1=y_1\quad\Longleftrightarrow\quad \tau_{xy}B=B .
$$

**Proof.** An exchange within one row preserves the partition. Conversely suppose one exchange across rows fixes $B$. For any ordered pair in distinct rows, permute the rows to carry the original two rows to the prescribed two. Independently permute the positions in each of these rows to reach the prescribed positions. This composite $p$ fixes $B$. Conjugation by $p$ carries the original exchange to the prescribed one, so every exchange across rows fixes $B$ as well.

Every permutation of a finite set is a product of exchanges. Indeed, if $p(a)\ne a$, composing on the left with $\tau_{a,p(a)}$ fixes $a$ without disturbing any point already fixed. Induction on the remaining positions proves the assertion. Thus every permutation would fix $B$, contrary to the second assumption. $\square$

The first assumption holds for $B_S(\pi)$ by Proposition 258.1 and `move_chart`. The second requires a genuine distinction in the proposed geometry. The number of rows and columns by itself cannot supply that distinction to an arbitrary action.

## 258.5 The decisive digit exchange

**Theorem 258.3.** At each nontrivial depth $0<t<n$, the proposed chart rules imply

$$
\boxed{\pi_t(x)=\pi_t(y)
\quad\Longleftrightarrow\quad \tau_{xy}\beta_{n,t}=\beta_{n,t}.}
$$

**Proof.** Use the common chart of all $n$ digits. Give weight $-1$ to the $t$ low digits and weight zero to the others. Its three threshold relations are exactly those in section 258.2. Exchange one low digit with one high digit. In the same chart this interchanges their weights. Write $G_1$ and $G_{t+1}$ for the exchanged independent centered Gaussian coordinates and $H$ for the sum of the other low coordinates. Each digit has variance $\log\ell>0$. If $t=1$, take $H=0$.

At cut zero the two events are

$$
E=\{H+G_1\le 0\},\qquad E'=\{H+G_{t+1}\le 0\}.
$$

Each has probability $1/2$. The event $|H|<1$, $G_1<-1$, $G_{t+1}>1$ has positive probability by independence and lies in $E\setminus E'$. The chart rule `events` identifies intersection with meet and probability with rank. Hence the meet has rank strictly below $1/2$. The two cuts differ. This supplies the changing permutation in Theorem 258.2. $\square$

**Corollary 258.4.** Two relabelings of an interior reference flag agree exactly when they give the same partition.

**Proof.** A permutation fixing the flag conjugates every invariant exchange to another invariant exchange. Apply Theorem 258.3 first to this permutation and then to its inverse. It preserves and reflects class membership. Conversely every permutation preserving the partition fixes the flag by Proposition 258.1. For two relabelings $f,g$ apply this equivalence to $g^{-1}f$. $\square$

The endpoints have unique partitions of the specified sizes. At the singleton endpoint every exchange permutes whole classes, so the exchange criterion by itself would give the wrong answer there. The restriction to interior depths matters.

## 258.6 All depths at once

Begin with the enclosing hierarchy of a regular $\ell$-branching tree of height $n$. Label the children of every class independently by $\ell$ symbols. Reading from the root gives every position an $n$-digit address. A class at replacement step $t$ fixes the first $n-t$ digits. One labeling therefore realizes all the quotient partitions simultaneously.

Proposition 258.1 removes the arbitrary enumerations once the partitions are fixed. Theorem 258.3 recovers each interior partition, and the endpoint sizes supply the remaining two. This gives a bijection between regular hierarchies on the labeled positions and the distinct simultaneous relabelings of the reference family at level $n$. The argument applies separately to each $n$. Compatibility maps between different residue levels are additional data.

At each step the variance increases by $\log\ell$. The uniform branching used here already supplies equal intervals. Addendum 256 establishes hypotheses under which equality of intervals can itself be deduced. Under `ht_chart` every reference cut has height zero even as the variance increases.

## 258.7 What is lost on forgetting arithmetic?

For $\ell=2,n=2,t=1$, exchange 0 with 1 in the partition $\{\{0,1\},\{2,3\}\}$. Nothing changes. Exchange 1 with 2 instead. The new pairs are $\{0,2\}$ and $\{1,3\}$. Every class still contains two positions. The two zero cuts now test independent digits, so their ranks are $1/2$ and their meet has rank $1/4$.

![A white row is a class. The colors identify the original partition. Only the exchange across classes changes the flag.](figures/Addenda251-258/258-swap.png)

The converse comparison is equally revealing. Give the same string of digits $a_i$ the interpretations

$$
\sum_{i=0}^{n-1}a_i\ell^i\in\mathbb Z/\ell^n\mathbb Z,
\qquad
\sum_{i=0}^{n-1}a_i T^i\in\mathbb F_\ell[T]/(T^n).
$$

Every high and low split agrees as a map of digit sets, as does truncation to the low digits. The same finite chart system thus gives identical reference flags. But the additive order of the unit is $\ell^n$ in the first ring and $\ell$ in the second. At four positions $1+1$ gives 2 and 0 respectively. This comparison tests the information contained in the partitions. It does not offer the second ring as a coefficient system satisfying the proposal.

## 258.8 Where the absolute shtuka uses the result

The construction `GalRep.shtuka` passes $\beta$ into `tensor`, which applies `spread` using a frame and scale, and then transports the result along a residue equivalence. The specification also uses the reference. The vector test `Vec` bounds maps out of it. The algebra condition in `ShtukaOf` includes a bound back to it using multiplication and trace. Replacing $\beta$ by $B_S(\pi_t)$ leaves these inputs unchanged.

The reference is recoverable as an encoding of the classification. No inverse to `spread` has been assumed. The finished shtuka has further requirements, including the representation, coefficient arithmetic, lattices and Frobenius action.

**The enclosing classification that R²D takes as primitive is structurally prior to the finite reference in this proposed absolute shtuka.** Which possibilities count together can be specified independently of the law of addition. The reference preserves that decision exactly.

## 258.9 Proof scope and sources

In `R2D.Addendum258`, `reassemble`, `split_block`, `digit_box`, `assemble_bound`, `next_class` and `saturated` verify the residue calculation. `threshold_independence` proves the three-range comparison. `generate`, `align_rows` and `spread_cross` yield `recovery` for any finite product with the specified action. `stabilizer` and `orbit_faithful` prove Corollary 258.4. The theorem `digit_recovery` uses a difference of meet ranks. The stronger `reference_recovery` derives that difference from the two rank identities and positive mass on the separating region, using $q=-H$ and bounds $-1,1$ for $q$. The theorem `four_positions` supplies an independent realization by relations. The Gaussian support calculation, the hierarchy interpretation and the application to the external definitions are mathematical arguments above. The Lean module has no dependency on a construction of the ambient system.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458). See also Addenda 245, 253 and 256–257.
- `constantterm/gln`, `Challenge.lean` at revision `2e2c0bf`. See [chart laws](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L27890-L27900), [reference](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28083-L28084), [vector test](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28144-L28150), [construction](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28275-L28283) and [representation specification](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L28665-L28689).

[Lean source for Addendum 258](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum258.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-258.pdf)
