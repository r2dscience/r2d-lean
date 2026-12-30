---
r2d_id: "addendum-255"
title: "R²D Addendum 255 — What Does Arithmetic Height Count?"
subtitle: "Compatible records, shared carries and sections before height"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 255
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

Take the same doubling rule twice. In two binary places, the only pairs of nonnegative integers satisfying $y=2x$ that fit are $(0,0)$ and $(1,2)$. Closing two such records separately gives four allowed combinations. Closing one record of four places gives eight. Where did the extra factor of two come from?

The lower part can now send a carry to the upper part. The enclosure determines whether two records must close separately or may close together. This changes the number of compatible realizations of one and the same rule. Under conditions established below, the logarithm of the factor released by joining records recovers a height.

![Joining two two-digit records admits a second set of four possibilities. Each line identifies a possible low and high pair.](figures/Addenda251-258/255-carry.png)

## 255.1 Three experiments with one classification

The distinction in Addendum 254 between arithmetic depth and joint cost has a third term. For $y=2x$ and a modulus $3^j$, $j\ge1$, the test offers $3^j$ possible inputs. Exactly three of these satisfy the reverse equation as well. The number of possible carries across a boundary between two binary records is two. Each number answers a different question.

Even at one fixed modulus the choice of the other classification matters. Modulo six, compare $X=(x,2x)$ with three readings, each meeting it only at zero over the rationals.

| Second reading | Additional condition | Common pairs |
|---|---|---|
| Diagonal | $x=0$ | $(0,0)$ |
| Horizontal | $2x=0$ | $(0,0),(3,0)$ |
| Reverse | $3x=0$ | $(0,0),(2,4),(4,2)$ |

The pairwise comparisons give one, two and three. Inferring an individual height from one such experiment requires a reason that the comparison captures the entire height of the chosen input.

## 255.2 Counting what can pass between records

Let $W_k$ count records of the forward graph $X_D$ of Addendum 254 with all coordinates in the integer interval $[0,2^k)$. The graph equation holds exactly. Only the input that doubles must fit in $k-1$ places. Thus, for positive $a,b,k$,

$$
W_k=2^{Dk-1},\qquad
\frac{W_{a+b}}{W_aW_b}=2.
$$

At the boundary after $a$ low places write $M=2^{a-1}$. The low input $u$ may take $M$ values producing carry zero and $M$ producing carry one. For either carry $c$, the upper input $v$ must satisfy $2v+c<2^b$, giving exactly $2^{b-1}$ choices. The other coordinates pass unchanged. The two carry classes therefore have equal size. Their logarithmic contribution per ambient coordinate is $(\log 2)/(2D)$, exactly the least height in the comparison family of §254.3.

**A criterion for a literal shared count.** Suppose the set $S$ of joined records is a subgroup of a product of finite abelian groups. Write $U,V$ for its projections and let $U_0,V_0$ consist of entries that can occur with zero in the other position. For $(u,v)\in S$ the rule $u+U_0\mapsto v+V_0$ is well defined and bijective by subtraction. Each matched pair of classes admits all $|U_0||V_0|$ combinations, by addition. If the two kernel sizes are the separate record counts, the joining ratio is exactly $|U/U_0|=|V/V_0|$.

This assumption matters. In binary words forbidding two adjacent ones, $W_1=2$ and $W_2=3$. The ratio $3/4$ measures a restriction on joint closure. It cannot count an integer number of shared labels.

## 255.3 A rank formula that eliminates the growth rate

Use natural logarithms in fixed units $c>0$ and put $R_k=c^{-1}\log W_k$, or let $R_k$ be an independently supplied section rank. Define the gain of joining records by

$$
B_{a,b}=R_{a+b}-R_a-R_b.
$$

Joining three records in either order gives the same result, since

$$
B_{a,b}+B_{a+b,d}=B_{a,b+d}+B_{b,d}.
$$

**Theorem 255.1.** Suppose $R_0=0$, the increments of $R_k$ are nondecreasing, and the deficits $D_k=kr-R_k$ increase to a finite $H$. Then

$$
B_{a,b}\uparrow H\quad\text{as }\min(a,b)\to\infty,\qquad
H=\lim_{k\to\infty}(R_{2k}-2R_k).
$$

*Proof.* Increasing $a$ by one changes the gain by the difference between the increments at $a+b+1$ and $a+1$. This is nonnegative, and symmetry gives the same for $b$. Substituting for $R$ cancels the linear terms and yields $B_{a,b}=D_a+D_b-D_{a+b}$. All three deficits tend to $H$. $\square$

In particular $B_{k,k}=2D_k-D_{2k}\le D_k\le H$. The full height is attained by the two-length comparison at $k$ exactly when $D_k=H$. The error is between $H-D_k$ and $2(H-D_k)$. The measurement itself requires only two lengths. In the finite counting case it is $c^{-1}\log(W_{2k}/W_k^2)$.

## 255.4 Sections in the proposed absolute geometry

Which height does the formula recover there? Work conditionally in the section system specified in the proposed absolute theory cited below. Let $X$ be an admissible bundle cut with its largest integral representative $F=\operatorname{sh}X$ in the section domain. Use the rank $r$, nonnegative height $h$ with closed sublevels, and distance $d(X,Y)=r(X)-r(Y)$ for $Y\le X$. Put $R_k=\operatorname{rk}\Gamma_k(F)$.

The full window has rank $k$ and leaves the section unchanged. The section rank rule and the definition of $H^0$ consequently give

$$
R_k=\sup_{Y\le X}\{k\,r(Y)-h(Y)\},
$$

where $Y$ ranges over bundle cuts. Here the sheaf comparison uses the largest representative of each $Y$. Every competing integral subobject has a saturation $Y\le X$. Replacing it by $\operatorname{sh}Y\le F$ preserves its generic rank and minimizes its height by maximality and the rule for inclusions with equal saturation. At this representative the sheaf and bundle heights agree. Conversely each such representative is admissible in the supremum.

The supremum is convex in $k$, so its increments increase. The zero cut gives $R_0=0$. Now

$$
D_k=\inf_{Y\le X}\{h(Y)+k\,d(X,Y)\}\uparrow L\le h(X).
$$

For $k\ge1$ choose $Y_k$ within $1/k$ of the infimum. Then $d(X,Y_k)\le(h(X)+1/k)/k$ and $h(Y_k)\le D_k+1/k$. Closed height sublevels give $h(X)\le\liminf h(Y_k)\le L$. Theorem 255.1 now recovers $h(X)$ from these ranks. This recovers a quantity already present in the section axioms. An independent construction has to specify the records before assigning that quantity.

**The importance of the boundary.** In this specification the integer graph $x\mapsto(x,2x)$ is a constant cut, as the image of the full cut by a fixed integer matrix. Its integral constant representative has $k$ free copies under the section rule for constants. Its section rank is $k$ in ordinary dimension units and its height is zero. The bounded integer experiment in §255.2 has binary log count $k-1$ for $D=1$. The missing digit records the upper bound on both coordinates. Identifying these two experiments would erase the condition responsible for the carry.

![In two experiments with the same doubling rule, only the bounded record loses one binary position.](figures/Addenda251-258/255-profiles.png)

## 255.5 Building the records first

Here is a construction in which a nonconstant graph has a genuine restriction at infinity. Choose a field $E$, put $z=1/t$, and let $O=E[z]_{(z)}$ be the ring of rational functions regular at $z=0$. Specify two finitely generated modules

$$
L\subseteq E[t]^d,\qquad M\subseteq O^d
$$

spanning the same $r$-dimensional space over $E(t)$. The first determines admissibility at finite points, the second at infinity. A record of integer width $b\ge0$ is a polynomial vector in

$$
V_b=\{P\in L:z^{b-1}P\in M\}.
$$

Every nonzero record has degree below $b$. For $v\in L$ nonzero let $a(v)$ be the least integer $a$ for which $z^av\in M$. This exists by the common span, and $a(v)\ge\deg v$.

**Theorem 255.2.** There is a polynomial basis $v_i$ of $L$ for which, writing $a_i=a(v_i)$,

$$
V_b=\bigoplus_i E[t]_{<b-a_i}\,v_i,\qquad
S_b=\dim_E V_b=\sum_i(b-a_i)_+.
$$

A nonpositive degree bound gives the zero space.

*Proof.* The polynomial module is free. Choose a basis minimizing the sum of its nonnegative delays $a_i$. The residues of $z^{a_i}v_i$ in $M/zM$ are independent. In a dependence, solve for a column of largest delay among the columns involved. Subtract the corresponding linear combination of $t^{a_i-a_j}v_j$ from that column. This preserves the polynomial basis and lowers its delay by at least one, a contradiction. Thus the scaled columns form a basis of $M$ over the local ring, since their reduction has invertible determinant. Expanding a record in both bases gives the degree bounds term by term. $\square$

In a finite field of size $q$, $|V_b|=q^{S_b}$. Joining widths $b,c$ yields logarithmic gain in base $q$ exactly $\sum_i a_i$ once both widths reach every delay. This threshold is exact. A single delay $a$ contributes $(b+c-a)_+-(b-a)_+-(c-a)_+$, at most $a$, with equality exactly when $a\le\min(b,c)$.

For the graph generated by $(1,t)$ at finite points and $(z,1)$ at infinity the delay is one. Its first projection has full generic scalar image and still requires the factor $z$ at infinity. Discarding the latter condition changes the answer from one to zero.

## 255.6 One test across replacement scales

For compatibility under refinement, work in characteristic zero at levels $n=1!,2!,\ldots$ with $t_n=t_{mn}^m$. Use inputs defined independently of a transcendental testing parameter $\alpha$ and extend the coefficient field to contain $\alpha$ and all roots needed below. Form $D_n=t_n^n-\alpha$ and set

$$
\Gamma_k=\{P/D_n^k:P\in V_{nk}\}.
$$

Rank is dimension divided by $n$. Substitution $t_n=u^m$ multiplies every delay by $m$, since the scaled columns remain bases after extension of both modules. Sorting coefficients by exponent modulo $m$ gives $m$ independent copies of every old record. The denominator is unchanged under substitution. Thus normalized ranks and normalized joining gains agree exactly. For each subset $I$ of directions, the score $b|I|-\sum_{i\in I}a_i$ is at most $S_b$, with equality for $I=\{i:a_i<b\}$. At width $w=b/n$ the resulting rank profile and height are

$$
R(w)=\sum_i(w-a_i/n)_+,\qquad H=\frac{\sum_i a_i}{n}.
$$

To realize the intermediate windows, order the $n$ roots of $D_n$ with all children of each old root consecutive under refinement. Repeat the ordered list $k$ times and let $Q_b$ be the product of its first $b$ linear factors. Use the scalar window of fractions $p/Q_b$ with $\deg p<b$. Its intersection coordinatewise with $\Gamma_k$ is $V_b/Q_b$. Indeed a numerator in the full space must be divisible by $D_n^k/Q_b$. This factor cancels inside $L$ because every test root avoids the zeros of the nonzero elementary divisors of $L$. At infinity the factor times $z^{nk-b}$ is a unit. These two facts give precisely the width-$b$ condition. Under refinement the product of all child factors of a root is its old factor after substitution. Thus the rational windows agree under the embedding. Their ranks extend continuously to real widths by the displayed piecewise linear formula.

One further test concerns what a projection can reveal. Choose the minimizing basis over the original coefficient field before adjoining the testing parameter. For a constant matrix $f$ over that original field, choose indices $I$ of columns whose images form a basis of the generic image of rank $r_f$. Enlarging the window by $d$ factors exposes at least

$$
\sum_{i\in I}\min(d,(b+d-a_i)_+)
\ \ge\ d r_f-\sum_i(a_i-b)_+
$$

new dimensions outside the old projected window. For the first bound choose coefficients of degree below each indicated minimum. A nonzero maximal minor of the selected images is a unit modulo $Q_{b+d}/Q_b$, by independence of the testing roots. Landing in the old window therefore forces each coefficient divisible by this degree-$d$ factor, hence zero. The second bound holds term by term, using the nonnegativity of the omitted deficits. This verifies a projection requirement that counts at separate lengths alone would miss.

The construction uses two integral conditions and a testing site. Selecting their counterparts at the arithmetic places of the absolute theory remains a separate problem. It is precisely here that the enclosure must specify which comparisons survive a change of representation.

## 255.7 Proof scope and sources

In `R2D.Addendum255` the Lean theorems `joint_identity`, `joint_limit` and `exact_iff` establish the joining identity, convergence and exactness under the stated order and deficit assumptions. For unequal lengths, `joint_identity` and `joint_limit` establish the two-variable limit. The variational step is also checked. In `PenaltyModel`, the cost of a candidate is its height plus a penalty for lost rank. The hypotheses give an infimum with arbitrarily close competitors, lower semicontinuity at the tested cut and growth of the penalty at a fixed positive rank loss. From them `penalty_mono`, `penalty_limit` and `gain_from_penalty` derive recovery from equal-length gains. `Scale` lists only the addition, comparison and small-tolerance laws used. `joining_ratio`, `two_carries` and `high_digit` give the bounded-record arithmetic. For every finite list of delays, `optimizer_bound` and `optimizer_exists` give the maximizing score. The lemmas `gain_exact`, `gain_mono`, `gain_cocycle`, `refine_slots`, `refine_gain` and `fresh_projection` prove the threshold, monotonicity, association, refinement and numerical projection bound.

The subgroup correspondence, logarithmic interpretation, identification of the absolute section rules with the variational model, polynomial basis construction and window and minor arguments are given in the text. The Lean results apply to their numerical profiles.

- Baker and Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458), and Addendum 254, §§1–4.
- Absolute shtuka specification, [section rules](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L12462-L12484). See also the [MIT reference copy](https://math.mit.edu/~drew/gln/challenge/Challenge.lean), lines 9725–9744, 9965–10002 and 11398–11464. In particular see `Sections`, `Γ_const`, `rk_inf_T` and `generation`.
- R²D research notes, *What Does Arithmetic Height Count?*, §§1–6, and *Sections Before Height*, §§1–5 and 8–13. The latter gives the construction for integral images and the further requirements for a completed system.

[Lean source for Addendum 255](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum255.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-255.pdf)
