---
r2d_id: "addendum-236"
title: "R²D Addendum 236 — The Angular Form of an Atomic Orbital"
subtitle: "Ordered agreement, the magic angle and the partition of a spherical response"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 236
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-28"
promotion_basis: "explicit_author_authorization_2026-12-28"
date: "2026-12-28"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 28, 2026  
**Status:** Author-approved for canon publication

## Abstract

The integrated manganese $3s\rightarrow3d$ response of $\alpha$-MnS is independent of direction within experimental precision. Resolving the same response in energy distinguishes two contributions whose relative weights vary with direction. We give a finite comparison of ordered pairs whose normalized excess agreement and complementary count reproduce these two angular weights. At the magic angle one axial contribution vanishes. The remaining contribution to the same crystal doublet ranges from zero to one third of the complete angular weight. We then construct the normalized angular weights of all $2\ell+1$ oriented classes of order $\ell$ by retaining the difference of two occupancies and the parity of one of them. Opposite differences give a unit total at every cap fraction. The identification with the squared spherical harmonics requires the calibrated area of a cap. Relative phases and orbital occupations require further comparisons.

## 236.1. Two observations of the same crystal

Amorese and co-workers [1] measured the manganese $M_1$ response in $\alpha$-MnS by nonresonant inelastic x-ray scattering. They varied the direction of the momentum transfer relative to the crystal axes. Integration over the $3s\rightarrow3d$ excitation gave the same intensity within experimental precision. The shapes of the spectra differed.

For a direction $22.6^\circ$ from $[100]$ toward $[110]$, the measured spectrum was fitted by $0.62$ times the spectrum in direction $[100]$ and $0.38$ times that in direction $[111]$. The two reference spectra resolve excitations of $e_g$ and $t_{2g}$ symmetry, respectively. The comparison retains a distinction that disappears upon integration.

[Addendum 218, §218.9](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-218-when-the-moon-returns.md#L328-L371) gives two assignments of tidal constituents which agree in their aggregate counts. In the crystal we can compare the aggregate and the partition in the same experiment. We first determine which count distinguishes the two contributions. We then consider its relation to the form of an individual orbital.

## 236.2. The agreement of two occurrences

Let an enclosing One distinguish three classes of sizes $a,b,c$ with $N=a+b+c>0$. Admit every ordered pair of occurrences, including a repeated occurrence. The count of pairs in the same class is $A=a^2+b^2+c^2$. The count of all pairs is $N^2$. This is the zero-difference comparison of [Addendum 213, §213.9](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-213-the-form-of-muscle.md#L168-L198) applied to three labels.

**Definition 236.1 (Excess agreement).** Put $p_x=a/N$, $p_y=b/N$, $p_z=c/N$. Measure agreement above the reference of three equal shares in units of the interval from equal shares to complete agreement. Denote this fraction by $E$ and its complement by $T$.

$$
C=\frac{A}{N^2},\qquad
E=\frac{C-1/3}{1-1/3},\qquad
T=1-E.
\qquad (236.1)
$$

The equal reference need not be attainable at the specified $N$.

**Proposition 236.1 (Two complementary counts).** The fractions in (236.1) satisfy

$$
\begin{aligned}
E&=\tfrac12[(p_x-p_y)^2+(p_y-p_z)^2+(p_z-p_x)^2],\\
T&=3(p_xp_y+p_yp_z+p_zp_x).
\end{aligned}
\qquad (236.2)
$$

In particular, $E=0$ precisely when $a=b=c$. The value $T=0$ requires all occurrences to have a common label.

**Proof.** The difference $3A-N^2$ is $(a-b)^2+(b-c)^2+(c-a)^2$. The difference $N^2-A$ is $2(ab+bc+ca)$. Division by $2N^2$ in the first case and multiplication by $3/(2N^2)$ in the second give (236.2). Each summand in the two expressions is nonnegative. The asserted equality conditions follow. $\square$

Clearing the denominator recovers the finite comparison. The polynomial identities continue to hold for all nonnegative real shares with sum one.

## 236.3. The five angular contributions of order two

Let the three crystal axes supply a spatial reference and let $(x,y,z)$ be the direction cosines of the momentum transfer. Use the physical assignment

$$
(p_x,p_y,p_z)=(x^2,y^2,z^2),\qquad x^2+y^2+z^2=1 .
\qquad (236.3)
$$

These are also the relative intensities of a complete real $p$ basis in this direction. Their use in (236.3) does not require a measurement of a $p$ excitation.

There are six symmetric products of the three direction cosines. One combination, the trace, is already fixed. The remaining five independent combinations give the real angular functions of order two. With the polar axis along $[100]$, use the following normalization [2].

$$
\begin{aligned}
D_1&=(3x^2-1)/2,& D_2&=\sqrt3\,(y^2-z^2)/2,\\
D_3&=\sqrt3\,xy,& D_4&=\sqrt3\,yz,\qquad D_5=\sqrt3\,zx .
\end{aligned}
\qquad (236.4)
$$

The cubic environment distinguishes the two diagonal contrasts of $e_g$ symmetry from the three mixed products of $t_{2g}$ symmetry.

**Theorem 236.1 (Angular partition of the complete order).** Under (236.3),

$$
D_1^2+D_2^2=E,\qquad
D_3^2+D_4^2+D_5^2=T,\qquad
\sum_{i=1}^5 D_i^2=1 .
\qquad (236.5)
$$

**Proof.** Since $3p_x-1=2p_x-p_y-p_z$, four times the first sum is $(2p_x-p_y-p_z)^2+3(p_y-p_z)^2$. Expansion gives twice the sum of the squared differences in (236.2). The three remaining squares sum to the second expression in (236.2). Equation (236.1) gives the last equality. $\square$

The complete angular sum is spherical. A single occupied orbital can have a strongly directional density. The physical inference from the sum to a particular material requires the weights with which the allowed transitions enter its measurement.

## 236.4. A single zero and the simultaneous equality

Let $\theta$ be the angle from $[100]$ and $\phi$ the azimuth from $[010]$ toward $[001]$. Then $x=\cos\theta$, $y=\sin\theta\cos\phi$ and $z=\sin\theta\sin\phi$. Write $P_2(x)=(3x^2-1)/2$.

**Theorem 236.2 (Partition on the magic cone).** At every direction satisfying $\cos^2\theta=1/3$,

$$
D_1=0,\qquad E=\tfrac34(p_y-p_z)^2
=\tfrac13\cos^2(2\phi),\qquad 0\leq E\leq\tfrac13 .
\qquad (236.6)
$$

Both diagonal contributions vanish precisely when the three shares are equal. The upper bound is attained precisely when one of the two remaining shares is zero.

**Proof.** The first zero fixes $p_x=1/3$. The other two shares sum to $2/3$, so their absolute difference is at most $2/3$. Its square is $(2/3)^2\cos^2(2\phi)$. The two equality conditions follow from (236.4). $\square$

| Direction on the cone | $(p_x,p_y,p_z)$ | $C$ | $E$ | $T$ |
|:---|:---:|:---:|:---:|:---:|
| In the $xy$ plane | $(1/3,2/3,0)$ | $5/9$ | $1/3$ | $2/3$ |
| Along $[111]$ | $(1/3,1/3,1/3)$ | $1/3$ | $0$ | $1$ |

Along $[111]$ each mixed product supplies one third of the total intensity. All eight signed body diagonals give this result. They specify four unoriented axes. The four sign triples in [Addendum 226, §226.1](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md#L30-L61) select one representative on each axis. Squaring alone leaves the orientation on each axis undecided.

[Addendum 219, §219.6](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-219-what-does-the-magic-angle-count.md#L222-L252) distinguishes one vanishing projection from simultaneous equality. Equation (236.6) gives the complete interval left open by that projection in the cubic comparison.

## 236.5. Comparison with the two measured scans

For arbitrary direction the angular weights are

$$
E(\theta,\phi)=P_2(\cos\theta)^2+
\tfrac34\sin^4\theta\cos^2(2\phi),\qquad T=1-E .
\qquad (236.7)
$$

In the first plane $\phi=0$. In the second plane $\phi=\pi/4$. The corresponding functions reduce to

$$
E(\theta,0)=1-\tfrac34\sin^2(2\theta),\qquad
E(\theta,\pi/4)=P_2(\cos\theta)^2 .
\qquad (236.8)
$$

![Calculated angular weights of the two cubic contributions in the two crystal planes](figures/236-scans.png)

*Figure 236.1. Calculated fractions of the complete response. Orange gives $E$ and green gives $T$. The dots mark the calculated values at the directions compared in the text. The measured spectra and fitted weights appear in [1], Figs. 2–4.*

The two reference directions give $(E,T)=(1,0)$ and $(0,1)$. With the assignment of the two resolved spectra in [1], the spectrum at an intermediate direction is represented by $E S_{100}+T S_{111}$. At the direction used in Fig. 4 of [1], (236.8) gives

$$
(E,T)_{\theta=22.6^\circ,\,\phi=0}
\simeq(0.622382,\,0.377618).
\qquad (236.9)
$$

These values round to the reported coefficients $0.62$ and $0.38$. No coefficient was fitted in (236.9). The calculation uses the cubic assignment common to (236.4) and the interpretation of the experiment in [1]. Agreement tests this assignment. The energy separation of $0.78$ eV measured in the crystal requires additional physical information.

## 236.6. The angular area preceding the radius

The preceding comparison used direction cosines. We now construct the polar dependence of an individual angular contribution from two complementary counts. Fix a polar reference. On the sphere the fraction of the area in a cap extending to $\theta$ is

$$
q=\frac{1-\cos\theta}{2},\qquad x=1-2q .
\qquad (236.10)
$$

The fraction is independent of the radius. Equal increments of $q$ give equal annular areas as fractions of the complete sphere. This is the calibrated shell comparison of [Addendum 204, §204.6](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L184-L215).

Normalize the angular probability of the axial $p$ state to one. Its density relative to uniform area is $3x^2$, since the integral of $(1-2q)^2$ from zero to one is $1/3$. Let $B(q)$ count the excess probability in the cap over its area fraction. Direct integration gives

$$
B(q)=\int_0^q [3(1-2u)^2-1]\,du
=2q(1-q)(1-2q).
\qquad (236.11)
$$

**Corollary 236.2.1 (The first axial node).** The cap containing the greatest excess axial $p$ probability in the northern hemisphere terminates at the first axial $d$ node.

**Proof.** Half the derivative of (236.11) is $1-6q(1-q)=P_2(1-2q)$. Its first zero occurs at $q_*=(1-1/\sqrt3)/2$. Its sign changes there from positive to negative. By (236.4) the corresponding axial $d$ intensity vanishes. $\square$

![Cap fraction at the maximum excess of axial p probability and the axial d node](figures/236-cap.png)

*Figure 236.2. The cap occupies $21.13\%$ of the complete area. The upper curve gives the accumulated excess. The lower curve gives the squared axial contrast at the cap boundary. The vertical scales differ.*

The zero concerns the contribution of the next annulus to the excess. Both the probability density per unit cap fraction and the accumulated excess are positive there.

## 236.7. The comparison of two occupancies

[Addendum 148, §148.10](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-148-bound-closure-across-gravitational-and-quantum-reads.md#L747-L844) supplies $2\ell+1$ oriented classes at angular order $\ell$. To assign an angular weight to each class, admit two independent copies of $\ell$ binary comparisons. Let $K$ count the first result in the copy with shares $q,1-q$, and let $J$ count it in a balanced copy. Record $m=J-K$ and the parity of $K$. For rational shares the two copies can be realized by finite multiplicities.

**Definition 236.2 (Signed occupancy difference).** With impossible binomial coefficients assigned zero, put

$$
\begin{aligned}
F_m(q)&=2^\ell\big[\Pr(J-K=m,\ K\ {\rm even})-\Pr(J-K=m,\ K\ {\rm odd})\big]\\
&=\sum_{i=0}^{\ell}(-1)^i
\binom{\ell}{i}\binom{\ell}{i+m}q^i(1-q)^{\ell-i}.
\end{aligned}
\qquad (236.12)
$$

The factor $2^\ell$ removes the common weight of the balanced assignments. For $\ell=1$ a reference of bias $b$ gives the unscaled equal-count contrast $(1-b)(1-q)-bq=1-b-q$. A zero at equal cap areas requires $b=1/2$. We use this same reference at every order.

**Proposition 236.2 (Equal occupancies).** $F_0$ is the unique polynomial of degree at most $\ell$ with $F_0(0)=1$ orthogonal to every lower degree under uniform cap area.

**Proof.** The product rule gives

$$
F_0(q)=\frac{1}{\ell!}\frac{d^\ell}{dq^\ell}
\big[q^\ell(1-q)^\ell\big]=P_\ell(1-2q).
\qquad (236.13)
$$

Integration by parts $\ell$ times gives zero against every lower degree. All boundary terms vanish. The orthogonal complement of the lower degrees in this polynomial space has dimension one. The value at zero fixes the multiple. The functions $q^i(1-q)^{\ell-i}$ have distinct lowest powers. Hence the normalization and orthogonality also determine the alternating coefficients of (236.12) at $m=0$. $\square$

For $\ell=2$ the even and odd terms have respective magnitudes $(1-q)^2+q^2$ and $4q(1-q)$. Each equals $2/3$ at $q_*$. The node is an equality of two nonzero counts in the stated units.

## 236.8. Normalization before angular calibration

**Theorem 236.3 (Opposite differences).** For $-\ell\leq m\leq\ell$ define

$$
W_m=\frac{(\ell+m)!(\ell-m)!}{(\ell!)^2}
\left|F_m F_{-m}\right|.
\qquad (236.14)
$$

The $W_m$ sum to one for every $q$. The identity holds as a finite count before the identification (236.10).

**Proof.** Write $q=A/(A+B)$ for nonnegative integers with $A+B>0$. Put $j=\ell-m$ and use $[z^j]$ for coefficient extraction. Define

$$
\begin{aligned}
U_j&=[z^j](B-Az)^\ell(1+z)^\ell=(A+B)^\ell F_m,\\
V_j&=[z^\ell](1+Az)^{2\ell-j}(-1+Bz)^j .
\end{aligned}
\qquad (236.15)
$$

The first identity uses $\binom\ell{j-i}=\binom\ell{i+m}$. Counting the choices of the initial and final labels in the opposite order gives

$$
\binom{2\ell}{j} V_j=
\binom{2\ell}{\ell}(-1)^{\ell+j}U_{2\ell-j}.
\qquad (236.16)
$$

Indeed the coefficient of $A^i B^{\ell-i}$ on the left has sign $(-1)^{j-\ell+i}$ and magnitude $\binom{2\ell}{j}\binom{2\ell-j}{i}\binom j{\ell-i}$. On the right the magnitude is $\binom{2\ell}{\ell}\binom\ell i\binom\ell{2\ell-j-i}$. Cancellation of factorials proves equality. For $m\geq0$, the two factors $F_m,F_{-m}$ have respective forms $(1-q)^m H_m$ and $(-q)^m H_m$ by shifting the index in (236.12). Thus $U_jV_j\geq0$ and (236.16) gives $W_m=U_jV_j/(A+B)^{2\ell}$.

Summing (236.15) by substitution now gives

$$
\begin{aligned}
\sum_{j=0}^{2\ell}U_jV_j
&=[z^\ell]\big[B(1+Az)-A(-1+Bz)\big]^\ell\\
&\hspace{31mm}\cdot\big[(1+Az)+(-1+Bz)\big]^\ell\\
&=(A+B)^{2\ell}.
\end{aligned}
\qquad (236.17)
$$

The cases $m<0$ follow by exchanging the differences. Continuity extends the normalized identity to real shares. $\square$

## 236.9. Identification of the angular functions

**Theorem 236.4 (Complete angular weights).** With the polar reference of (236.10) and unit-normalized complex spherical harmonics [2],

$$
W_m(q)=\frac{4\pi}{2\ell+1}
\left|Y_\ell^m(\theta,\phi)\right|^2 .
\qquad (236.18)
$$

**Proof.** For $0\leq m\leq\ell$, the common polynomial in the proof of Theorem 236.3 is

$$
H_m=\sum_{i=0}^{\ell-m}(-1)^i\binom\ell i\binom\ell{i+m}
q^i(1-q)^{\ell-m-i}.
$$

Differentiating the product in (236.13) a further $m$ times gives
$F_0^{(m)}=(-1)^m(\ell+m)!\,H_m/\ell!$. In the Condon–Shortley convention the associated Legendre function at $1-2q$ is $[q(1-q)]^{m/2}F_0^{(m)}(q)$. Substitution in the normalized harmonic gives (236.14). Opposite orders have equal squared magnitudes. $\square$

Put $s=q(1-q)$. In order of increasing $m$, the three shares for $\ell=1$ are $(2s,x^2,2s)$. The difference of the axial share and either transverse share is $P_2(x)$. At $s=1/6$ the three are equal. The five shares for $\ell=2$ then satisfy

$$
(6s^2,6sx^2,(1-6s)^2,6sx^2,6s^2)
=\left(\tfrac16,\tfrac13,0,\tfrac13,\tfrac16\right).
\qquad (236.19)
$$

The three equal shares refer to the complex basis. A real transverse pair resolves an additional azimuthal distinction. The crystal functions in (236.4) use that distinction. Reconstruction of their individual amplitudes from the complex functions requires the relative phases, including $e^{im\phi}$. Equation (236.18) alone loses those phases.

## 236.10. Conclusion

A single direction on the magic cone fixes the axial zero. The same zero is compatible with the entire interval (236.6) of weights in the crystal doublet. The second angular comparison distinguishes the diagonal equality from a cancellation in one projection.

The enclosing comparison specifies the admitted pairs and the distinction retained between their occupancies. The signed difference and its reverse determine a normalized angular partition before any radius is assigned. Under the cap calibration this partition gives the complete squared angular functions of each order. In the crystal, resolving the measured energy distinguishes two contributions to an unchanged integrated response.

The remaining question concerns the variation of an orbital along a fixed direction. The count of radial nodes in Addendum 148 leaves their positions undetermined. Addendum 237 considers that comparison.

## References

[1] A. Amorese et al., [Selective Orbital Imaging of Excited States with X-Ray Spectroscopy: The Example of $\alpha$-MnS](https://doi.org/10.1103/PhysRevX.11.011002), *Physical Review X* **11**, 011002 (2021), Figs. 2–4.

[2] NIST Digital Library of Mathematical Functions, [§14.7, Rodrigues formulas](https://dlmf.nist.gov/14.7#ii) and [§14.30, spherical harmonics and addition theorem](https://dlmf.nist.gov/14.30).

## Formal verification

The accompanying Lean 4.19.0 project contains 68 named theorems. The finite comparison uses integer counts with the denominators cleared.

| Result | Lean modules |
|:---|:---|
| Ordered pairs, the two diagonal contrasts, the three mixed contributions, both scans and the magic-angle cases | Partition |
| Signed binary comparison, reversal, nonnegativity and normalization of every order | Contrasts |

The continuous cap calibration, differentiation, integration and identification with spherical harmonics are established in the text. The measured spectra and their interpretation are external physical inputs. The supplementary calculations compare (236.18) with the spherical harmonics through order twelve.
