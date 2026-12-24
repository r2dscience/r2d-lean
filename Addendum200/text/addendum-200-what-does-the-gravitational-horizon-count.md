---
r2d_id: "addendum-200"
title: "R²D Addendum 200 — What Does the Gravitational Horizon Count?"
subtitle: "Native logarithmic multiplicity, reciprocal comparison, and the projected gravitational count"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 200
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

**I have counted the distinctions that survive replacement. Why should the same count read as a logarithmic multiplicity?**

In Addendum 198 I recovered the circular and spherical coefficients from the native multiplicity landscape. In Addendum 199 I distinguished the complete shell count from the receiving count and recovered their ratio of four. The remaining question was whether the projected gravitational count measures horizon log multiplicity. I do not begin with the gravitational entropy law, a temperature, or a surface populated with bits. I return to the finite enclosing count and ask what one native replacement preserves.

## 200.1. What is counted before replacement?

The enclosing boundary admits assignments of two marks to $2m$ distinguishable roles, $m>0$. Its multiplicity and relative deficit are

$$
W_m(k)=\binom{2m}{m+k},\qquad
q_m(k)=\ln\frac{W_m(0)}{W_m(k)},
\quad -m\le k\le m.
\qquad (200.1)
$$

The One is the multiplicity. The subordinate ones are the admitted assignments. A label is a distinction made by a boundary, not one of the assignments counted by its multiplicity.

Let the complete comparison admit triples whose summed deficits are at most $s\ge0$. The receiving boundary retains the first two readings and does not require the identity of the third. By Theorem 199.1, its label domain is

$$
D_m(s)=\{(a,b):q_m(a)+q_m(b)\le s\},
\qquad N_m(s)=|D_m(s)|.
\qquad (200.2)
$$

The attainable zero continuation establishes equality of the projected and two-reading domains at every finite resolution. Addenda 198–199 give

$$
P(s)=\lim_{m\to\infty}\frac{N_m(s)}{m}=\pi s.
\qquad (200.3)
$$

The normalization is the product of the two native spacings $m^{-1/2}$. Neither a physical radius nor the occupancy of the labels has been assumed.

The question is not whether the retained labels have a geometric representation. It is whether the compatibility they retain supplies the unit of logarithmic multiplicity in that representation.

## 200.2. What is one native multiplicity comparison?

**Theorem 200.1 (elementary comparison).** The peak and its nearest nonzero imbalance satisfy

$$
\frac{W_m(0)}{W_m(1)}=\frac{m+1}{m},\qquad
q_m(1)=\ln\left(1+\frac1m\right).
\qquad (200.4)
$$

Consequently,

$$
\frac{m}{m+1}\le m q_m(1)\le1,
\qquad \lim_{m\to\infty}m q_m(1)=1.
\qquad (200.5)
$$

**Proof.** The factorials in the adjacent binomial coefficients cancel. Apply $1-1/x\le\ln x\le x-1$ to $x=1+1/m>0$. The two bounds converge to one. $\square$

The two nearest signed neighbors ($+1$ and $-1$) have the same multiplicity. They supply one reciprocal comparison, not two additional distinguishable receiving labels.

The native logarithmic comparison tends to zero as the number of labels admitted at a fixed threshold increases. The matched rate is a consequence of (200.1). I have not assigned a logarithmic weight of one to a geometric cell.

## 200.3. Which multiplicity is replaced?

Choose a fixed maximum threshold $S>0$ and retain the same comparison owner $J_m=D_m(S)$ for every $0\le s\le S$. For each $j\in J_m$, admit a subordinate comparison with multiplicity $W_m(0)$ when $j\in D_m(s)$ and $W_m(1)$ otherwise. The reference admits $W_m(1)$ at every label.

These two fibers are native binomial assignment domains. The condition on their joint enclosure is that the comparison choices admit every joint combination: the domain of complete comparison assignments is the Cartesian product of the admitted fibers. Multiplication here is the count of a specified enclosing compatibility, not an assembly process that creates the enclosure.

The two integer cardinalities are

$$
\begin{aligned}
M_m(s)&=W_m(0)^{N_m(s)}W_m(1)^{|J_m|-N_m(s)},\\
M_m^{\rm ref}&=W_m(1)^{|J_m|}.
\end{aligned}
\qquad (200.6)
$$

**Theorem 200.2 (native count-to-log comparison).** With one independently composable elementary native comparison per retained label, define

$$
H_m(s)=\ln\frac{M_m(s)}{M_m^{\rm ref}}.
\qquad (200.7)
$$

Then at every finite resolution,

$$
H_m(s)=N_m(s)\ln\left(1+\frac1m\right),
\qquad
\frac{m}{m+1}\frac{N_m(s)}m
\le H_m(s)\le\frac{N_m(s)}m.
\qquad (200.8)
$$

In the limit,

$$
\boxed{
\lim_{m\to\infty}H_m(s)=P(s)=\pi s .
}
\qquad (200.9)
$$

**Proof.** Cancel the unchanged fibers from the two counts in (200.6). Take the logarithm and apply (200.5). Equation (200.3) and the squeeze theorem give (200.9). $\square$

The same comparison for $s\ge t\ge0$ gives

$$
\lim_{m\to\infty}\ln\frac{M_m(s)}{M_m(t)}
=\pi(s-t)=P(s)-P(t).
\qquad (200.10)
$$

The common owner matters. The ratios are ratios of exact integer counts; their continuum limits need not be integers. At $s=0$ the center label may remain at finite resolution, with a contribution $q_m(1)$ that vanishes in the limit. I can use the empty receiving domain as the comparison reference or compare to the central domain; both yield the same limiting differences.

The entire unnormalized count $M_m(s)$ is not the horizon entropy. Its common reference contribution must be distinguished from the count carried by replacement.

## 200.4. Must the continuation be centered?

An elementary comparison made at the outer admitted continuation is generally not a comparison with the peak. Its directed increment is

$$
q_m(k+1)-q_m(k)=\ln\frac{m+k+1}{m-k}.
\qquad (200.11)
$$

An outer continuation at $k=O(\sqrt m)$ need not have an increment of order $1/m$. I therefore compare the two neighboring continuations reciprocally.

For $-m<k<m$, let

$$
\begin{aligned}
\eta_m(k)&=\frac{q_m(k+1)+q_m(k-1)-2q_m(k)}{2}\\
&=\frac12\ln\frac{W_m(k)^2}{W_m(k-1)W_m(k+1)}.
\end{aligned}
\qquad (200.12)
$$

This is the mean logarithmic comparison of two marked reference changes. The neighboring reference states need not both be admitted under the original threshold; the comparison can involve changed enclosing thresholds. It is not an assignment of two simultaneously occupied continuations.

**Theorem 200.3 (reciprocal comparison).** For every interior $k$,

$$
\eta_m(k)=\frac12\left[
\ln\left(1+\frac1{m+k}\right)
+\ln\left(1+\frac1{m-k}\right)\right].
\qquad (200.13)
$$

In particular, $\eta_m(0)=q_m(1)$. If $|k|\le K\sqrt m$ for fixed $K$, then $m\eta_m(k)\to1$ uniformly on these comparisons.

**Proof.** Apply the adjacent binomial identity in both directions to obtain the integer ratio in (200.12). By the same logarithm bounds as (200.5),

$$
\frac{m}{m+|k|+1}\le m\eta_m(k)
\le\frac{m}{m-|k|}.
\qquad (200.14)
$$

Both bounds tend uniformly to one on the stated domain. $\square$

Let $k_m^*(j)$ be the largest admitted nonnegative continuation for $j\in D_m(s)$. Its existence and uniform bounded scaled range follow from Addendum 199. For fixed $s$ and sufficiently large $m$ each $k_m^*(j)<m$. Using (200.14),

$$
\boxed{
\lim_{m\to\infty}
\sum_{j\in D_m(s)}\eta_m(k_m^*(j))=\pi s .
}
\qquad (200.15)
$$

Indeed, the sum is bounded by the count $N_m(s)/m$ multiplied by the two uniform bounds. This is the normalized log ratio of the corresponding two-reference product comparison; the one-half in (200.12) counts the comparison per marked reference, not an adjustable coefficient.

The directed gradient cancels in the reciprocal comparison; the native curvature survives. The result is not tied to an occupied subordinate identity.

## 200.5. Does a projected label by itself determine its multiplicity?

Three distinctions must be preserved in this argument.

**First: the elementary comparison.** For a fixed positive integer $h$, repeated use of (200.11) gives

$$
q_m(h)=\sum_{j=0}^{h-1}\ln\left(1+\frac{2j+1}{m-j}\right),
\qquad
\lim_{m\to\infty}m q_m(h)=h^2.
\qquad (200.16)
$$

For the limit, multiply each summand by $m$ and apply the logarithm bounds; the limits sum to the first $h$ odd integers. A two-step comparison gives $4\pi s$, not $\pi s$. The native unit matters.

**Second: the number of comparisons.** Assigning $p$ independent elementary comparisons to each retained label leaves its projected label domain unchanged but raises the relative count in (200.7) to the $p$th power. Its limiting logarithm is $p\pi s$. The receiving boundary must count one elementary comparison, rather than an independently retained collection, for each label.

**Third: joint compatibility.** Equal single-label multiplicities need not specify joint multiplicity. If two comparison domains each admit $a$ assignments, independent admission counts $a^2$ joint assignments. The shared-identity diagonal admits $a$; both projections still contain all $a$ assignments. Replacing $a$ by $b$ gives a relative logarithmic comparison of $2\ln(a/b)$ in the first case and $\ln(a/b)$ in the second. For $N$ labels, the fully shared comparison retains only one such ratio regardless of $N$.

Independent composability has an exact enclosing criterion: if a nonempty joint domain permits every coordinate to be replaced by any admitted value of that coordinate while keeping the others fixed, that domain is the product of its projections. Starting with any admitted joint assignment, sequentially replace its coordinates by those of the target tuple. All intermediate assignments remain admitted; hence the target belongs to the domain. No subordinate process generates this compatibility.

Thus the sufficient condition in Theorem 200.2 can be stated entirely in terms of a native comparison and the enclosing joint relation. The projected domain alone does not impose it. Both the native unit and the joint admissibility must belong to what is carried.

## 200.6. Is the logarithm merely a count of the assignments already admitted?

For comparison, sum the earlier two-reading binomial weights over the admitted labels:

$$
T_m(s)=\sum_{(a,b)\in D_m(s)}W_m(a)W_m(b).
\qquad (200.17)
$$

Its total at unrestricted threshold is $16^m$. The threshold and Gaussian limits in Addendum 198 (or the associated bounded-domain weighted Riemann sum) yield

$$
\lim_{m\to\infty}\frac{T_m(s)}{16^m}
=\frac1\pi\int_{x^2+y^2\le s}e^{-(x^2+y^2)}\,dx\,dy
=1-e^{-s}.
\qquad (200.18)
$$

Here the central binomial asymptotic $W_m(0)/4^m\sim1/\sqrt{\pi m}$ supplies the normalization. The resulting relative log between two positive thresholds is $\ln[(1-e^{-s})/(1-e^{-t})]$, not $\pi(s-t)$.

The receiving comparison does not add up the previous subordinate multiplicities. It replaces the One with one and counts the compatible comparison at the new boundary. This is why (200.9) is not obtained merely by summing the Gaussian weights.

## 200.7. What does the gravitational horizon count?

In Addendum 199 the complete shell and receiving measures in the common native frame are

$$
L_3(r)=4\pi r^2,\qquad P(r^2)=\pi r^2.
\qquad (200.19)
$$

Here $r$ is a dimensionless threshold coordinate. Introduce the common calibrated ruler of Addendum 52, $\ell_P^2=G\hbar/c^3$, and the physical areal radius $r_H=\ell_P r$. Then $A_H=4\pi r_H^2$ and

$$
P_H=\pi\frac{r_H^2}{\ell_P^2}
=\frac{A_H}{4\ell_P^2}.
\qquad (200.20)
$$

**Corollary 200.4 (conditional horizon comparison).** If the gravitational receiving boundary carries precisely one independently composable elementary native comparison per retained distinction, its relative horizon logarithmic multiplicity is the projected count. For two comparable horizon enclosures in the common reference,

$$
\boxed{
\Delta\ln W_H=\frac{\Delta A_H}{4\ell_P^2}.
}
\qquad (200.21)
$$

If the zero-area reference has unit effective multiplicity, then

$$
\boxed{
\ln W_H=\frac{A_H}{4\ell_P^2},\qquad
S_H=k_B\ln W_H=\frac{k_Bc^3A_H}{4G\hbar}.
}
\qquad (200.22)
$$

The first identification uses (200.10) and (200.20). The second fixes the additive reference constant; unit multiplicity is not derived from the vanishing projected measure alone. The common physical area calibration is inherited, not obtained from the dimensionless binomial comparison.

No horizon temperature, reversible thermodynamic area exchange, gravitational entropy law, or assumed bit density enters the native count-to-log derivation. The resulting quarter can be compared independently with the common-clock result of Addendum 190.

I have derived the logarithmic identification in a native enclosing model and specified the condition that the physical horizon must satisfy. I have not assumed that every projected horizon label corresponds to a separately occupied object, nor that a physical horizon must admit this exact joint relation simply because its projected geometry agrees.

## 200.8. Finite checks

The independent computation evaluates exact integer adjacent and reciprocal ratios, the common-owner integer products, and the limiting counts directly from binomial deficits. At unit threshold the following results emerge.

| $m$ | $N_m(1)/m$ | $H_m(1)$ | Outer reciprocal sum |
|---:|---:|---:|---:|
| 64 | 3.078125 | 3.054325 | 3.074315 |
| 256 | 3.113281 | 3.107216 | 3.112805 |
| 4,096 | 3.137939 | 3.137556 | 3.137932 |
| 16,384 | 3.139221 | 3.139125 | 3.139220 |
| 262,144 | 3.141300 | 3.141294 | 3.141300 |
| Limit | $\pi$ | $\pi$ | $\pi$ |

At $m=262144$ the two-step comparison gives 12.565177, approaching $4\pi$. The earlier assignment-weight sum instead gives $T_m(1)/16^m\approx0.632086$, approaching $1-e^{-1}$. Both checks discriminate the proposed count from other counts on the very same landscape. Integer identities are exact; the high-resolution admission tests use floating-point evaluations of the native logarithms.

## 200.9. Area before radius; compatibility before information

I did not populate a surface with independently defined bits and add their entropies. I began with the enclosing multiplicity. I counted the distinctions that survive replacement and asked which native comparison their receiving enclosure admits.

In this architecture, the geometric projected count and the log multiplicity comparison are two reads of the same native enclosing compatibility. The coefficient is not supplied by the subordinate realizations; their identities may be unreadable at the receiving boundary. Nor does information traverse that boundary to produce its geometry. Information is the metaphor we use to account for the replacement.

**The gravitational horizon question is now a question of which comparison the enclosing boundary retains: does it carry exactly one elementary reciprocal comparison for each distinction, with no additional independent comparison hidden in the physical reading?**

The finite count establishes that the same primitive landscape admits a logarithmic read equal to its projected measure. The further physical task is to identify this particular joint compatibility and the unit reference at the gravitational readability horizon.

### References and formal verification

R²D Part I (September 25, 2026); Addenda 43, 52, 163, 171–172, 185, 189–190, 198 and 199. The threshold and receiving-count results used here are established in [Addendum 198](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html) and [Addendum 199](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html). The distinct common-clock comparison is in [Addendum 190](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html).

The accompanying Lean 4.19.0 development contains 28 named theorems. It proves the adjacent and reciprocal binomial identities, unit logarithm bounds and limit, exact common-owner integer product and relative logarithm, transfer of the receiving-count limit to the native logarithmic limit and differences, reciprocal finite-sum bounds and limit for sublinear continuation bounds, the independent-copy scaling, the coordinatewise replacement criterion for rectangular compatibility, and the conditional quarter identity. The earlier threshold convergence, the fixed multi-step limit (200.16), and weighted Riemann-sum comparison (200.18) are manuscript arguments, not additional end-to-end Lean theorems. The physical horizon mapping and unit reference remain explicit hypotheses. The verification record and theorem index specify the formal scope.
