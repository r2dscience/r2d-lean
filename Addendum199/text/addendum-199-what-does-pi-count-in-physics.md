---
r2d_id: "addendum-199"
title: "R²D Addendum 199 — What Does π Count in Physics?"
subtitle: "Receiving counts, reference exchange, and a common origin of geometric coefficients"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 199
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

**I count the area of the possibilities at one boundary. I replace what I counted with one at the next boundary. What does the new boundary count?**

In [Addendum 198](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html) I recovered the coefficients of a circular and a spherical comparison from the same symmetric multiplicity landscape, without beginning with a spatial radius. Here I ask whether the relations among those coefficients, including the factor of four, follow from what one enclosing boundary retains from another. I ask first what must agree under replacement; I introduce the physical readings afterwards.

## 199.1. What did I carry into the new count?

Let the boundary admit the complete assignments of two marks to $2m$ distinguishable roles, with $m>0$. As in (198.1)–(198.2) I count readings by imbalance:

$$
W_m(k)=\binom{2m}{m+k},\qquad
q_m(k)=\ln\frac{W_m(0)}{W_m(k)},\qquad -m\leq k\leq m.
\qquad (199.1)
$$

A complete comparison of $d$ independent readings has

$$
Q_{d,m}(\mathbf{k})=\sum_{i=1}^d q_m(k_i),\qquad
B_{d,m}(s)=\{\mathbf{k}:Q_{d,m}(\mathbf{k})\leq s\}.
\qquad (199.2)
$$

I count each joint reading once at the receiving boundary. In Addendum 198, Theorem 198.2, I established the limit

$$
\begin{aligned}
C_d(s)&=\lim_{m\to\infty}m^{-d/2}|B_{d,m}(s)|=v_ds^{d/2},\\
v_d&=\frac{\pi^{d/2}}{\Gamma(1+d/2)}.
\end{aligned}
\qquad (199.3)
$$

The independent count products and common native comparison spacing $m^{-1/2}$ specify this family. They do not place a mark in physical space. The Gaussian at the subordinate boundary is a peak-normalized multiplicity, not a probability that selects a realization.

I now specify the receiving distinction without specifying which of the admitted subordinate realizations gives it.

## 199.2. Which continuation does the receiver need to count?

Take $d\geq2$. Let $\mathbf{j}$ denote the first $d-1$ readings, and let $k$ denote the remaining reading. The receiving boundary distinguishes $\mathbf{j}$ but not $k$. It counts a retained label if at least one continuation is admitted. Two continuations that give the same $\mathbf{j}$ can replace one another in this count.

**Theorem 199.1 (receiving-count identity).** At every finite resolution,

$$
\{\mathbf{j}:\exists k\geq0,\ (\mathbf{j},k)\in B_{d,m}(s)\}
=B_{d-1,m}(s).
\qquad (199.4)
$$

**Proof.** All deficits are nonnegative. If $Q_{d-1,m}(\mathbf{j})+q_m(k)\leq s$, then $Q_{d-1,m}(\mathbf{j})\leq s$. Conversely $k=0$ is available and $q_m(0)=0$. Neither direction of the equivalence requires the number of compatible continuations. $\square$

The same argument applies to any finite retained domain with score $a$, and a continuation domain with score $b\geq0$ attaining zero. If its minimum is instead $t$, the new threshold for the retained domain is $s-t$. The receiving boundary must admit the zero (or the stipulated minimum); it is not enough to declare that an unspecified direction has been discarded.

For finite integer tests choose $s=\ln R$, with $R\geq1$ rational. The admission test is

$$
W_m(0)^d\leq R\prod_{i=1}^{d}W_m(k_i).
\qquad (199.5)
$$

Clearing denominators leaves an integer comparison. Multiplying a permitted retained count by the attainable peak $W_m(0)>0$ proves the converse in (199.4); the upper bound on any other continuation proves the forward implication.

Here is one immediate example, with four roles per comparison. The weights are $1,4,6,4,1$ on imbalances $-2,-1,0,1,2$. At threshold $R=2$, the admitted ordered pairs are $(0,0)$, $(1,0)$, $(-1,0)$, $(0,1)$ and $(0,-1)$. Their first labels give three distinct readings. The receiving count is three, not five.

I carried One into the new count as one. I did not carry the number of ways that the subordinate boundary gave me One as a weight on the one.

### Which outer continuation is associated with a retained label?

Within each nonnegative continuation fiber select its largest admitted mark $k^*$. Every nonempty finite ordered fiber has exactly one such mark. This is a mathematical representative for the comparison, not an occupied subordinate identity that the receiver must recover.

For fixed $s$, (198.6) restricts $k^*$ to $O(\sqrt m)$. For all sufficiently large $m$, $k^*<m$, and the exact neighboring deficit increment is

$$
q_m(k+1)-q_m(k)=\ln\frac{m+k+1}{m-k}.
\qquad (199.6)
$$

At the largest admitted mark the remaining deficit is nonnegative and smaller than this increment, which is $O(m^{-1/2})$ uniformly on the bounded scaled domain. Thus the outer representative approaches the one-sided threshold in the quadratic limit. Counting the projected labels does not require finding this representative; it only requires (199.4).

Combining (199.4) with Addendum 198 yields the receiving count

$$
\boxed{
P_d(s):=\lim_{m\to\infty}m^{-(d-1)/2}
\big|\{\mathbf{j}:\exists k\geq0, (\mathbf{j},k)\in B_{d,m}(s)\}\big|
=C_{d-1}(s).
}
\qquad (199.7)
$$

The finite identity is exact. The passage to its continuum expression uses the threshold-limit theorem of Addendum 198; it is not a count of finite points on an infinitely thin surface.

## 199.3. How many comparisons survive redistribution?

In Theorem 198.4 I specified a particular enclosing comparison: the redistribution of thresholds preserves the sum of their receiving counts. Apply this test to the projected count in (199.7).

**Theorem 199.2 (projected redistribution).** Within the family (199.3), for $d\geq2$,

$$
\big[\ P_d(s+t)=P_d(s)+P_d(t)\ \text{for all }s,t\geq0\ \big]
\quad\Longleftrightarrow\quad d=3.
\qquad (199.8)
$$

**Proof.** Taking $s=t=1$ requires

$$
v_{d-1}2^{(d-1)/2}=2v_{d-1}.
$$

The coefficient is positive, and the map $x\mapsto 2^x$ is injective. Hence $(d-1)/2=1$ and $d=3$. Conversely $P_3(s)=\pi s$ is additive. $\square$

I have selected two retained comparisons and one continuation comparison. I did not assume three spatial coordinates. I required that the receiving count survive every redistribution of the given threshold. The requirement is additional enclosing compatibility: a boundary that admits different replacements need not select three comparisons.

In particular, the exact finite count does not need to make redistribution additive at each lattice spacing. The linearity in (199.8) concerns the limiting count.

## 199.4. What is the relation between the two areas?

Only now introduce the dimensionless threshold coordinate $r=\sqrt{s}$, $r>0$. Denote the complete radial shell measure per unit increment of that coordinate by

$$
L_d(r)=\frac{d}{dr}C_d(r^2)=d v_dr^{d-1}.
\qquad (199.9)
$$

This derivative reads a limiting count change, not a count of finitely many marks at exactly one radius.

**Theorem 199.3 (shell–receiving comparison).** At common native resolution,

$$
\frac{P_d(r^2)}{L_d(r)}=\frac{v_{d-1}}{d v_d}.
\qquad (199.10)
$$

In the selected three-comparison family,

$$
\boxed{
P_3(r^2)=\pi r^2,\qquad
L_3(r)=4\pi r^2,\qquad
\frac{P_3(r^2)}{L_3(r)}=\frac14 .
}
\qquad (199.11)
$$

**Proof.** Substitute (199.3) and (199.7) and cancel the common factor $r^{d-1}$. For $d=3$, $v_2=\pi$, $v_3=4\pi/3$. $\square$

The same ratio for two, three and four complete comparisons is respectively $1/\pi$, $1/4$ and $2/(3\pi)$. In general it is $\Gamma(d/2)/(2\sqrt\pi\,\Gamma((d+1)/2))$. Increasing $d$ by two multiplies it by $d/(d+1)$. Thus even a quarter is specific to a particular comparison.

The quotient counts a projected label once. It does not identify all outer marks or transfer the full shell measure onto those labels. In the selected Euclidean representation the one-sided shell admits a familiar additional read. Write its positive continuation as $z=\sqrt{r^2-|\mathbf{y}|^2}$. The shell measure above the transverse element $d^2\mathbf{y}$ is $(r/z)d^2\mathbf{y}$ and its component normal to the receiving plane is $z/r$. Their product is $d^2\mathbf{y}$. Thus the projected count corresponds to a direction-cosine-weighted one-sided shell, not to the unweighted hemisphere count $2\pi r^2$.

**I changed what counts as one before I assigned a sphere or a disk to either count.**

## 199.5. Is three enough?

Suppose that the retained two comparisons each use $2m$ roles, but the discarded comparison uses $8m$ roles. Continue to use the common spacing $m^{-1/2}$ for every label. With scaled imbalances $x,y,z$, the limiting score is now $x^2+y^2+z^2/4$. The receiving comparison still has the complete two-direction count $\pi s$, since the zero of the third comparison remains attainable. But the full threshold count has doubled, so

$$
L_3(r)=8\pi r^2,\qquad
\frac{P_3(r^2)}{L_3(r)}=\frac18.
\qquad (199.12)
$$

The projected count still passes (199.8). I did not change the number of comparison directions. I changed the relative native resolution. If the two comparisons have their own calibrated spacings and use them instead, the interpretation of the radial threshold changes.

Can a further enclosing test select the common comparison?

### The general quadratic reference

Choose a dimensionless real comparison frame and a positive definite symmetric form $H$. This is the quadratic limiting read, not a primitive physical metric. In a frame with last unit reference $u$, write

$$
Q(\mathbf{y},z)=\mathbf{y}^{\mathsf T}A\mathbf{y}
+2z\,b^{\mathsf T}\mathbf{y}+h z^2,
\qquad h=u^{\mathsf T}Hu>0.
\qquad (199.13)
$$

The receiving comparison asks whether any continuation is available. For a coupled comparison use all real continuations (or take the outer branch relative to the conditional minimum). Completion of the square gives

$$
Q=h\left(z+\frac{b^{\mathsf T}\mathbf{y}}h\right)^2
+\mathbf{y}^{\mathsf T}\left(A-\frac{bb^{\mathsf T}}h\right)\mathbf{y}.
\qquad (199.14)
$$

Thus the new comparison is the Schur-complement threshold. The omitted mark can attain its conditional minimum. The common frame used to compare reference directions is specified by the enclosing comparison. In particular, a switch of reference is not a change in physical observer.

Put $H_u=A-bb^{\mathsf T}/h$. Completing the square also gives the block determinant identity $\det H=h\det H_u$. A linear change of comparison coordinates supplies the determinant factor in the threshold count: a positive form $K$ has coefficient $v_j/\sqrt{\det K}$ on $j$ labels. This follows by the linear transformation $K^{1/2}$ to the unit quadratic domain and its Jacobian; it is a representation of the count, not an assumption that physical space has unit volume elements.

Consequently,

$$
\begin{aligned}
P_{H,u}(s)&=\frac{v_{d-1}\sqrt{u^{\mathsf T}Hu}}{\sqrt{\det H}}s^{(d-1)/2},\\
L_H(r)&=\frac{d v_d}{\sqrt{\det H}}r^{d-1}.
\end{aligned}
\qquad (199.15)
$$

The second expression is the derivative of the threshold measure. Away from the common symmetric normalization it is not asserted to be the Euclidean surface area of an ellipsoid.

**Theorem 199.4 (reference-exchange selection).** Within this quadratic comparison, the projected count at a fixed positive threshold is independent of the normalized reference direction if and only if $H=\alpha I$, $\alpha>0$.

**Proof.** The only reference-dependent factor in (199.15) is $\sqrt{u^{\mathsf T}Hu}$. Constancy for all unit comparison directions gives $u^{\mathsf T}Hu=\alpha$. Take each coordinate reference $e_i$: $H_{ii}=\alpha$. Take $(e_i+e_j)/\sqrt2$ for $i\ne j$: $(H_{ii}+2H_{ij}+H_{jj})/2=\alpha$, so $H_{ij}=0$. The converse is direct. $\square$

In fact, these individual and paired tests suffice; no spectral assumption is necessary. After the common comparison scale is adopted, $H=I$ in the rescaled coordinates. A different overall $\alpha$ does not change this symmetry but it does change the native correspondence between threshold and radius before that calibration. The receiving boundary supplies the comparison, and the background supplies its ruler and clock.

There are two distinct selection tests: redistribution selects the number of independent comparisons; reference exchange selects equality of their quadratic comparisons. Neither test establishes the physical identity of a particular enclosure by itself.

## 199.6. The gravitational shell read

In [Addendum 41](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-041-gravitational-area-occurs-before-areal-radius.html) I introduced gravitational area before areal radius. Let a physical reference ruler have calibrated the common shell measure. If the retained gravitational support $J_G$ is the same on these compatible shells, its support read per unit of the shell measure is

$$
gA_G=J_G,\qquad
A_G=4\pi r^2,\qquad g=\frac{J_G}{4\pi r^2}.
\qquad (199.16)
$$

Here $r$ is the subsequently calibrated areal radius. In the circular/Keplerian reference of Addenda 40–41, $J_G=4\pi\mu_G$ and $\mu_G=GM$ after gravitational calibration.

The inverse-square exponent in (199.16) does not require a bottom-up story of a force spreading through space. The coefficient is the complete shell comparison of (199.11). Conservation of the support read and its physical magnitude are the stipulated gravitational compatibility and calibration; I have not supplied $G$ by counting binomial coefficients.

The weak-field tidal-source read of [Addendum 39](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-039-source-compatibility-occurs-before-the-einstein-tensor.html) has coefficient $4\pi$. Within its selected four-dimensional metric and conserved linear source comparison, trace reversal supplies the additional factor of two in the Newtonian calibration:

$$
R_{\hat0\hat0}=\frac{4\pi G}{c^2}\rho
=\frac{\kappa_G c^2\rho}{2},\qquad
\kappa_G=\frac{8\pi G}{c^4}.
\qquad (199.17)
$$

The same shell coefficient is readable in the electric flux comparison of [Addendum 80](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-080-conserved-oriented-coupling-occurs-before-the-maxwell-source-equations.html) with its own source normalization. The $4\pi$ can be placed in the definition of the source unit or in the shell read. It is not a determination of the electrical or gravitational coupling constant.

## 199.7. Why do the two radiative readings differ by four?

[Addendum 70](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-070-subordinate-replacement-occurs-before-blackbody-radiation.html) distinguishes the admitted recurrence classes from their repeatable occupancy. For a common frequency ruler $f$, the calibrated spatial recurrence ruler is $c/f$. The area per recurrence class is then $(c/f)^2$. Its inverse supplies the boundary recurrence-class density; the comparison clock also supplies the frequency resolution.

Write $g_{\rm EM}$ for the independent response channels of the selected electromagnetic read and $x=hf/(k_BT)$. Repeatable occupancy supplies the mean $\bar n=1/(e^x-1)$. Multiplying the class count by the occupancy and energetic read gives

$$
B_f(T)=g_{\rm EM}\frac{hf^3}{c^2}\frac{1}{e^x-1}.
\qquad (199.18)
$$

A three-comparison isotropic read admits two transverse linear response directions after a nonzero propagation reference is specified. This is a rank statement, not yet a count of separately occupiable physical modes. Addenda 70 and 147 specify $g_{\rm EM}=2$ for the physical electromagnetic class. A scalar response, a longitudinal response or additional independent species would require a different count.

The same directional multiplicity has two receiving reads: the complete directional shell and its one-sided projected count. With the common ruler and recurrence propagation calibration,

$$
u_f=\frac{4\pi}{c}B_f,\qquad
F_f=\pi B_f,\qquad
\boxed{F_f=\frac c4u_f}.
\qquad (199.19)
$$

The dimensionless coefficients in both reads have been recovered from (199.11): one counts every shell increment; the other counts each admitted transverse label once. The factor $c$ calibrates the time required to compare density with flux. With $g_{\rm EM}=2$ this gives

$$
u_f=\frac{8\pi hf^3}{c^3}\frac1{e^x-1}.
\qquad (199.20)
$$

Thus the $8\pi$ in a radiation spectrum and the $8\pi$ in (199.17) need not be separately assigned geometric primitives. Both contain the complete shell coefficient. The additional two in (199.20) counts response channels, while the additional two in (199.17) belongs to trace reversal in a different receiving comparison.

## 199.8. What does the second occurrence of π in the thermal coefficient count?

Integrating the radiance requires the recurrence-order comparison, not another spatial shell. For positive $x$,

$$
\frac1{e^x-1}=\sum_{n=1}^{\infty}e^{-nx},\qquad
\int_0^\infty\frac{x^3}{e^x-1}\,dx
=6\sum_{n=1}^{\infty}\frac1{n^4}.
\qquad (199.21)
$$

The first identity is the sum of the relative weights over repeatable occupancies. All terms of the integral are nonnegative. Exchanging sum and integral by nonnegative convergence, each $n$ counts an independently marked recurrence order and $\int_0^\infty x^3e^{-nx}\,dx=6/n^4$.

Can the remaining coefficient be read from a finite cycle without giving its marks physical positions? Mark an ordered cyclic comparison of $N=2m+1$ places in centered turns $t_j=j/N$ for $-m\leq j\leq m$. Count each place once. The quadratic reading has variance

$$
\begin{aligned}
V_N&=\frac2{N^5}\sum_{j=0}^m j^4-
\left(\frac2{N^3}\sum_{j=0}^m j^2\right)^2\\
&=\frac{(N^2-1)(N^2-4)}{180N^4}.
\end{aligned}
\qquad (199.22)
$$

The polynomial sum identities prove this exact expression. In the limiting comparison, $V_N\to1/180$. The cyclic characters are the finite complex marks of the recurrence of Addendum 72; their orthogonality is an equality of counts. The continuous turn coordinate gives $t\in[-1/2,1/2]$ and the periodic function $t^2$. Its constant coefficient is $1/12$, and two integrations by parts give the nonconstant Fourier coefficient $(-1)^n/(2\pi^2n^2)$ for $n\ne0$. Parseval's equality gives the same variance as the sum of the nonconstant squared coefficients:

$$
\frac1{80}-\frac1{144}=
\sum_{n\ne0}\frac1{4\pi^4 n^4}
=\frac1{2\pi^4}\sum_{n=1}^{\infty}\frac1{n^4}.
\qquad (199.23)
$$

Hence

$$
\sum_{n=1}^{\infty}\frac1{n^4}=\frac{\pi^4}{90},\qquad
\int_0^\infty\frac{x^3}{e^x-1}\,dx=\frac{\pi^4}{15}.
\qquad (199.24)
$$

This is a cyclic comparison, not a second count of geometric volume. The normalization of a complete turn is the same number $2\pi$ given by the unit two-direction shell. This correspondence uses the ordered cyclic representation of the recurrence; it does not follow from the unordered Gaussian label count alone.

**Theorem 199.5 (calibrated thermal coefficient).** With the recurrence, occupancy, transverse response count and background calibration of (199.18)–(199.20), the integrated outward read is $F=\sigma T^4$, where

$$
\boxed{
\sigma=\frac{2\pi^5 k_B^4}{15h^3c^2}
=\frac{\pi^2 k_B^4}{60\hbar^3c^2}.
}
\qquad (199.25)
$$

**Proof.** Integrate $F_f=\pi B_f$ over positive frequencies, use $x=hf/(k_BT)$ and (199.24). Substituting the full-turn calibration $h=2\pi\hbar$ gives the second expression. $\square$

The first expression displays the projected area coefficient and the cyclic fourth-order correspondence. The second writes the same coefficient against the angular recurrence convention. Not every written factor of π belongs to a distinct physical count.

## 199.9. Does the gravitational quarter count the same distinctions?

In the common native reference, the quarter in (199.11) is geometric. If the gravitational boundary retains the projected comparison of a complete shell in units of the common Planck area, the proposed retained label measure is

$$
P_H=\pi\frac{r_H^2}{\ell_P^2}
=\frac{A_H}{4\ell_P^2}.
\qquad (199.26)
$$

This is the form of the dimensionless horizon entropy. But have I identified what the horizon counts as a label, and have I identified its multiplicity?

A receiver that admits only $N$ retained independent distinctions could assign $2^N$ realizations to the same set of labels. Another could assign $3^N$. Both have the same label count, but their logarithmic multiplicities are respectively $N\ln 2$ and $N\ln 3$. A symmetric count of labels cannot supply the missing multiplicity calibration.

The gravitational calculation of [Addendum 190, Section 190.9](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) compares two independently calibrated reads at a common clock:

$$
\left(\frac{8\pi GL}{c^4}\right)
\left(\frac{\hbar c}{2\pi L}\right)
=4\ell_P^2.
\qquad (199.27)
$$

Here $L$ is the de Sitter horizon areal radius and $\ell_P^2=G\hbar/c^3$. In that comparison the common-clock normalization cancels, and the factor of four is a physical area-per-log-multiplicity calibration when the reversible exchange identification is admitted. The first read specifies the magnitude of the area change per energy; the second is the thermal energy referred to the same clock.

In (199.11) I obtained a four by changing what the receiving boundary counts. In (199.27) I obtained a four by comparing two calibrated physical reads. Their equality is a test of a possible common enclosure, not permission to identify the two comparisons without establishing the mapping. To do so I must determine which horizon distinctions survive replacement, which continuation becomes unreadable, and why the native projected measure reads $\ln W_H$ in that calibration. No particular projected mark or normal direction is asserted to be globally retained on a physical horizon.

The count-to-entropy identification is the remaining physical question, not an additional assumption about how gravity pushes.

## 199.10. Finite comparison checks

The accompanying independent computation verifies 75 finite projected-set identities on exact integer binomial counts: $m=1,\ldots,5$, $d=2,3,4$, $R=1,2,3,5,10$. It also checks the unique maximal nonnegative continuation of every retained label. At high resolution the computation uses the exact adjacent-ratio formula evaluated by floating-point logarithms, not a test of membership in a preassigned disk or sphere. It counts three-direction labels by summing the conditional counts. Centered finite differences at $r=1$ use width $m^{-1/4}$.

| $m$ | Receiving count | Full shell estimate | Ratio |
|---:|---:|---:|---:|
| 256 | 3.113281 | 12.816406 | 0.242914 |
| 4096 | 3.137939 | 12.621277 | 0.248623 |
| 16384 | 3.139221 | 12.597481 | 0.249194 |
| 262144 | 3.141300 | 12.574567 | 0.249814 |
| Limit | $\pi$ | $4\pi$ | $1/4$ |

The unequal-resolution comparison of (199.12) leaves the receiving count unchanged, while its shell estimate at $m=262144$ is 25.148888 and the ratio is 0.124908, approaching $8\pi$ and $1/8$. The check verifies why the additional common-reference requirement matters. Finite count differences at threshold two versus two counts at threshold one tend to zero; exact additivity at finite resolution is not required.

An independent enumeration of 519 positive definite symmetric three-comparison integer forms tests the Schur determinant identity and the individual and paired reference-exchange conditions. Exactly the three scalar forms pass the equal-count reference tests. The calculation also checks (199.22) with exact rational arithmetic and discrete cyclic Parseval identities, and independently evaluates the integral in (199.24). The integral is approximately 6.49393940226682. These computations are checks of the specified mathematical comparisons, not new physical measurements.

## 199.11. Area before radius

I have counted a projected label before specifying which continuation supplies it. Redistribution of that count selects two retained comparisons and one continuation comparison. Exchanging the reference selects equality of the quadratic comparison scales within the selected family. Their complete shell and receiving counts give $4\pi$ and $\pi$ at unit threshold.

The same mathematical comparison supplies the coefficients of the gravitational shell and the directional radiation read. The complete ordered recurrence supplies its own normalization. Repeatable occupancy gives the integrated thermal coefficient. The calibrated physical readings select particular enclosures of this architecture; they need not all retain the same subordinate distinctions.

**π is a dimensionless measure of enclosing compatibility in this family. The different geometric coefficients tell me what the next boundary counts, not how geometry organizes the subordinate realizations.**

### References and formal verification

R²D Part I (September 25, 2026); Addenda 39–43, 52, 70, 72, 80, 147, 155, 167, 189–190, 195 and 198. The primary threshold-count limit and its finite binomial construction are in [Addendum 198](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html). The clock and horizon calibration used in (199.27) and its limitations are given in [Addendum 190](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html).

The accompanying Lean 4.19.0 development contains 57 named theorems and 12 examples. It proves the finite real and integer projection identities, their binomial specialization, the unique maximal continuation, projected redistribution selection, the quarter and stretched eighth, Schur completion and the three-comparison determinant identity, reference-exchange selection, conditional physical coefficient identities, the exact finite cycle variance, and the complete thermal integral using Mathlib's proved fourth-order zeta identity. The manuscript's independent cyclic Parseval derivation is given in (199.22)–(199.24). The formal development distinguishes these results from the continuum representation and physical premises. In particular, the full lattice-threshold convergence of Addendum 198, the asymptotic boundary representative, the determinant-to-measure change for general quadratic forms, and the physical identification of horizon log multiplicity are not claimed as end-to-end Lean derivations. The verification record and theorem index report the exact formal scope.
