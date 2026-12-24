---
r2d_id: "addendum-198"
title: "R²D Addendum 198 — π Before Radius"
subtitle: "Gaussian multiplicity, recursive replacement, and Keplerian closure"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 198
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

**I can count the area of the possibilities before I assign a radius to any of them. What then does π measure?**

In [Addendum 167](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-167-multiplicity-before-geometry.html) I distinguished enclosing multiplicity from its geometric representation. In [Addendum 189](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-189-entropy-as-squared-length.html) I calculated the count represented by a squared distance before assigning a position to either point. Here I ask whether the area of a symmetric multiplicity landscape supplies the constants of circular and spherical geometry and the count relationships of Keplerian closure.

## 198.1 What did I count under the bell curve?

Let the enclosing relation admit every assignment of two marks to $2m$ distinguishable roles, where $m>0$. Count the roles bearing one mark. The reading $k$ is its difference from $m$. Write

$$
W_m(k)=\binom{2m}{m+k},\qquad -m\leq k\leq m.
\qquad (198.1)
$$

The possible count of the reading is the cardinality of a classification fiber as in Part I. The comparison, not the realization of a particular assignment, supplies this count. Thus $W_m(0)$ is the largest fiber. I compare the multiplicity of each reading with that of the middle reading:

$$
q_m(k)=\ln\frac{W_m(0)}{W_m(k)},\qquad
R_m(k)=\frac{W_m(k)}{W_m(0)}=e^{-q_m(k)}.
\qquad (198.2)
$$

I have not given either mark a position in space. On four roles the multiplicities of the five readings are $1,4,6,4,1$. At one boundary these are sixteen distinct assignments; at a receiving boundary they are five distinguishable readings.

The sum of the relative multiplicities is $4^m/W_m(0)$. Take the native imbalance spacing $1/\sqrt m$ and define the peak-normalized area

$$
I_m=\frac{1}{\sqrt m}\sum_{k=-m}^m R_m(k)
=\frac{4^m}{\sqrt m\binom{2m}{m}}.
\qquad (198.3)
$$

The factor $1/\sqrt m$ is the spacing of the nondegenerate quadratic limit below, not a spatial unit. The square of this comparison has the exact finite expression

$$
I_m^2=\frac{16^m}{m\binom{2m}{m}^2}
=\left(2+\frac1m\right)\prod_{j=1}^{m}
\frac{(2j)^2}{(2j-1)(2j+1)}.
\qquad (198.4)
$$

The last identity follows by expanding the factorials. The classical Wallis product is $\pi/2$ [1]. Thus $I_m^2\to\pi$ and $I_m\to\sqrt{\pi}$. I can compute the finite quantities before giving either of the readings a geometric interpretation. The Gaussian is peak normalized; a probability density normalized to unit integral is a different read.

**Theorem 198.1.** On compact sets of the scaled imbalance $x=k/\sqrt m$, $q_m(k)-x^2$ tends uniformly to zero. The peak-normalized limit is $e^{-x^2}$, and its integral is $\sqrt\pi$.

**Proof.** Symmetry reduces the comparison to $k\geq0$. The ratio of consecutive binomial coefficients gives

$$
q_m(k)=\sum_{j=1}^{k}\ln\frac{m+j}{m-j+1}.
\qquad (198.5)
$$

For $k\leq D\sqrt m$ with fixed $D$, the summands are $(2j-1)/m+O_D(j^2/m^2)$, uniformly for large $m$. The sum of the first terms is $k^2/m$; the error is $O_D(m^{-1/2})$. Also, for all $0\leq k\leq m$, $\ln(1+t)\geq t/(1+t)$ gives

$$
q_m(k)\geq\sum_{j=1}^{k}\frac{2j-1}{m+j}
\geq \frac{k^2}{2m}.
\qquad (198.6)
$$

The uniform compact limit and the summable Gaussian tail bound justify the scaled Riemann-sum limit in (198.3). Equation (198.4) fixes its value. $\square$

## 198.2 How many distinguishable readings did I keep?

Take $d\geq1$ independent copies of this complete count. Every combination of their assignments is admitted; the compatible multiplicities multiply. Their logarithmic differences add:

$$
Q_{d,m}(\mathbf k)=\sum_{j=1}^d q_m(k_j).
\qquad (198.7)
$$

Take **one** at the receiving boundary for each joint imbalance reading whose difference is no greater than $s\geq0$. The receiving boundary does not count the earlier ways of giving that reading a second time. Define

$$
B_{d,m}(s)=
\{\mathbf k\in\{-m,\ldots,m\}^d:Q_{d,m}(\mathbf k)\leq s\},
\qquad
C_{d,m}(s)=m^{-d/2}|B_{d,m}(s)|.
\qquad (198.8)
$$

This is a new count, not the sum of Gaussian weights. The admission test can be performed at finite resolution by comparing the product of integer binomial coefficients with the product of their peak coefficients times $e^{-s}$. For rational ratios it uses integer comparisons alone.

**Theorem 198.2 (threshold count).** For fixed $d\geq1$ and $s\geq0$,

$$
\boxed{
C_d(s):=\lim_{m\to\infty}C_{d,m}(s)
=\frac{\pi^{d/2}}{\Gamma(1+d/2)}s^{d/2}.}
\qquad (198.9)
$$

**Proof.** Equation (198.6) bounds the scaled points admitted by any fixed threshold. On that bounded domain equation (198.5) converges uniformly to the sum of the squared scaled imbalances. For $s>0$ the limit threshold surface has zero $d$-dimensional measure: for fixed first $d-1$ coordinates at most two last coordinates meet the equality. Squeezing the sets between thresholds $s-\eta$ and $s+\eta$, then taking $\eta\downarrow0$, justifies the Riemann-sum limit. At $s=0$ only the central tuple is admitted and the scaled count tends to zero.

Dilation of all $d$ scaled imbalances by $\sqrt s$ gives $C_d(s)=C_d(1)s^{d/2}$. To compute the coefficient, use the identity $e^{-Q}=\int_Q^\infty e^{-t}dt$ on the limiting comparison and interchange the nonnegative integrals. The product of the one-direction integrals in Theorem 198.1 gives

$$
\pi^{d/2}=\int_0^\infty e^{-s}C_d(s)\,ds
=C_d(1)\Gamma(1+d/2).
\qquad (198.10)
$$

Neither the coefficient of a disk area nor a sphere volume was used in the computation. $\square$

Only now use $r=\sqrt s$ as a coordinate on the threshold. I obtain

$$
\begin{array}{c|c|c}
d& C_d(r^2)&dC_d(r^2)/dr\\
\hline
2&\pi r^2&2\pi r\\
3&4\pi r^3/3&4\pi r^2
\end{array}
\qquad (198.11)
$$

The last column counts the limiting measure per unit increment of the threshold coordinate $r$. In the selected quadratic Euclidean representation it reads circumference or surface area. Differentiation concerns the continuum count; it does not assert that a shell of zero width contains a nonzero finite number of lattice points. The dimension $d$ is the number of independent admitted comparisons, not a dimension deduced for physical space.

**The area and volume coefficients follow from the count before radius is introduced.** This is the sense of *area before radius* in Addendum 167. The coefficient $\pi$ belongs to this dimensionless symmetric quadratic comparison. A ruler and a clock, or a different choice of independent comparisons, are not supplied by (198.9).

## 198.3 Did I carry the prior multiplicity into the count?

I have so far discarded the earlier multiplicities when defining what counts as one in (198.8). Suppose instead that I retain their weights. In two directions the total peak-normalized weighted measure is $\pi$; its fraction admitted by threshold $s$ is

$$
F(s)=\frac1\pi\int_{Q_2\leq s}e^{-Q_2}\,d^2x
=\frac1\pi\int_0^s e^{-t}\,d(\pi t)
=1-e^{-s}.
\qquad (198.12)
$$

By contrast the count of new distinguishable readings gives $\pi s$. At $s=1,2,4$, the latter in units of $\pi$ gives $1,2,4$; the inherited normalized fractions are approximately $0.6321,0.8647,0.9817$.

The previous Gaussian landscape has not changed. I have changed the comparison that establishes the unit of the receiving count. This is the distinction of Addendum 189. The many ways of giving one joint reading constitute One. At the next boundary I can count their common identity as one. The full lower-level count has not been destroyed; it is not an additional weight on this receiving comparison.

## 198.4 What comparison makes an ellipse a focus-referenced closure?

In [Addendum 158, Sections 158.2–158.4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html) I began with a cyclic comparison and two unequal quadrature reads. Here I use the two-dimensional count in (198.9) to construct the conditional recurrence measure specified there.

Let the phase labels have an ordered cyclic interpolation $\phi$. Give the two distinguishable reads scale parameters $u\geq v>0$, writing

$$
w(\phi)=u\cos\phi+i v\sin\phi.
\qquad (198.13)
$$

The phase interpolation and the choice of these two read amplitudes specify a comparison; neither is an independently moving physical object. At the receiving boundary admit the identification $w\sim-w$. The quadratic read $z=w^2$ distinguishes precisely the nonzero pairs up to this identification, with zero a singleton. The half-phase interval already realizes one receiving return.

In the quadratic representation,

$$
z=f+a\cos(2\phi)+ib\sin(2\phi),\quad
a=(u^2+v^2)/2,\quad b=uv,\quad f=(u^2-v^2)/2.
\qquad (198.14)
$$

Hence $a^2-b^2=f^2$. After reversing both coordinate signs and shifting the anomaly, the receiving orbit has read

$$
x=a(\cos E-e),\qquad y=b\sin E,\qquad
e=f/a,\qquad b=a\sqrt{1-e^2},\quad 0\leq e<1.
\qquad (198.15)
$$

The reference $z=0$ is a focus. The retention of the antipodal identification and the anisotropic quadratures are the additional comparison that selects this geometry; the symmetric Gaussian count alone would not select an eccentricity or require this quotient. The quadratic correspondence is the classical Bohlin–Levi-Civita representation discussed in Addendum 158.

## 198.5 What determines the weight of a recurrence?

At each admitted phase of (198.13) retain the threshold

$$
s(\phi)=|w(\phi)|^2.
\qquad (198.16)
$$

Give that phase precisely the compatible receiving labels in a *second* complete two-direction comparison (198.8) with threshold $s(\phi)$. Count each auxiliary label once. At finite resolution the enclosing domain is a disjoint union of these conditional label sets over phase labels. Its cardinality is their sum, not the product of marginal counts taken from separately unconstrained domains. As the comparisons are refined, a uniform density $p>0$ of phase labels per unit phase in the continuum count gives

$$
d\mathcal N_K=p C_2(s(\phi))\,d\phi
=p\pi |w(\phi)|^2d\phi.
\qquad (198.17)
$$

The earlier distinction-weighted recurrence measure has become an explicitly constructed enclosing count. I have not inferred it from a force or from a preexisting orbital velocity.

**Theorem 198.3 (areal recurrence).** In the comparison of (198.13)–(198.17), equal increments of the receiving count read equal oriented swept areas about the focus.

**Proof.** The quadratic pairing gives

$$
\frac12\operatorname{Im}(\bar z\,dz)
=|w|^2\operatorname{Im}(\bar w\,dw)
=uv|w|^2\,d\phi.
$$

Thus the ratio of the swept area increment to (198.17) is $uv/(p\pi)$, independent of phase. The normalized recurrence from closest approach, $E=0$, is

$$
\frac{\mathcal N_K(E)}{\mathcal N_{K,\mathrm{total}}}
=\frac{1}{2\pi a}\int_0^E a(1-e\cos t)\,dt
=\frac{E-e\sin E}{2\pi}.
\qquad (198.18)
$$

Here $E=2\phi$ up to the fixed anomaly shift. If the background assigns equal durations to equal receiving count increments, (198.18) gives Kepler's equation and the constant areal recurrence of Kepler II. $\square$

The count supplies a uniform areal read in the receiving phase, not a constant angular rate about the focus. The physical clock relation is an explicitly separate calibration.

## 198.6 Would three directions do as well?

If I give every phase the complete $d$-direction comparison of (198.8), its conditional count is proportional to $s^{d/2}$. For a noncircular ellipse $s$ varies over an interval of positive values. The ratio of the swept area to this count is proportional to $s^{1-d/2}$; it is constant exactly for $d=2$.

I can ask an enclosing question without naming an orbit. Suppose I permit two conditional thresholds to replace one another provided their sum is retained. Require the combined count to survive every such replacement. Write $g$ for the count of one threshold with $g(0)=0$. Compare $(s,t)$ with $(s+t,0)$. The requirement is

$$
g(s+t)=g(s)+g(t).
\qquad (198.19)
$$

**Theorem 198.4 (redistribution selection).** A continuous nonnegative $g$ on the nonnegative reals satisfying (198.19) and $g(0)=0$ has $g(s)=g(1)s$. Among the positive threshold-count families $C_d(s)$ of (198.9) the only such family has $d=2$.

**Proof.** Additivity fixes the value on nonnegative integers and then on rationals; continuity gives the result on the nonnegative reals. Alternatively, monotonicity follows from nonnegativity and suffices. In (198.9), the comparison $C_d(2)=2C_d(1)$ requires $2^{d/2}=2$, hence $d=2$. $\square$

I required the count to survive redistribution, not simply that the individual threshold readings have a given marginal count. This requirement is a particular enclosing comparison, not a consequence of the cardinality of the Gaussian domain alone. The theorem does not assign a physical dimension to the world.

## 198.7 What fixes the complete recurrence?

For one fixed phase density $p$, the count in (198.17) integrated over a half-phase interval is $p\pi^2 a$. This is a linear scale read. It is not Kepler III.

To specify the phase density across a family of enclosures, use a reversible circular reference whose threshold equals the mean retained quadratic distinction:

$$
\frac1\pi\int_{\phi_0}^{\phi_0+\pi}|w(\phi)|^2d\phi=a,
\qquad R=\sqrt a.
\qquad (198.20)
$$

The shell count in (198.11) is $2\pi R$. The antipodal identification permits half that reference measure, $\pi R$. Specify a common native phase resolution on these reference shells, so that the density of phase labels per radian is $p=R$ in the dimensionless count normalization. The shell is a reference for phase counting, not the arc length of the anisotropic ellipse; a constant density per unit ellipse arc would not give (198.17).

**Theorem 198.5 (complete shell–area count).** With the comparison of Theorem 198.3, the reference shell condition (198.20), and $p=\sqrt a$,

$$
\boxed{
\mathcal N_K=\pi^2a^{3/2},\qquad
\mathcal N_K^2=\pi^4 a^3.}
\qquad (198.21)
$$

**Proof.** The admitted half-reference shell count is $\pi R$; the mean compatible receiving label measure is $\pi a$. Their product is just the integral in (198.17). Their product does not depend on the eccentricity because the complete phase average (198.20) depends only on $a$. Squaring the product gives (198.21). $\square$

At finite resolution the sum of the conditional label counts is the size of the joint domain. It can be furnished with a complete reciprocal return by giving the distinct pairs a common cyclic order and admitting one visit to each pair in that order. This is a construction of a compatible return, not a proof that every actual recurrence is transitive. A phase-only return, a different ordering with several cycles, or a different phase density across scales can read a different period.

Choose common background ruler and clock units $\ell_B,t_B>0$, let $a_{\rm phys}=\ell_B a$, and identify the period with the complete return count, $T=t_B\mathcal N_K$. Then

$$
\frac{T^2}{a_{\rm phys}^3}
=\frac{t_B^2\pi^4}{\ell_B^3}.
\qquad (198.22)
$$

This recovers the Kepler III exponent and a dimensionless geometric coefficient under the specified normalizations. The physical coefficient, including a representation in terms of gravitational parameters, requires the background units. As in Addendum 158, I have not recovered a physical force constant just from counting. A common shell resolution and the complete-return/clock comparison have supplied the scale dependence.

## 198.8 What if I refuse the replacement?

Retain the original Gaussian weights instead of counting each new threshold label once. Equation (198.12) then gives $1-e^{-s}$ in place of $s$ after normalization. In the selected focus-referenced ellipse, the swept area still has a weight proportional to $s$. Their ratio $s/(1-e^{-s})$ is strictly increasing for $s>0$: its derivative has numerator $1-(1+s)e^{-s}>0$. For a noncircular ellipse it is not constant. So this change alone removes the equal-area timing.

For the circular family with reference shell density $\sqrt a$, the total becomes proportional to $\sqrt a(1-e^{-a})$. Its small-$a$ behavior is $a^{3/2}$, but its large-$a$ behavior is $\sqrt a$. Holding the phase density fixed instead would give total count proportional to $a$ even with correct replacement. These are distinct enclosing comparisons of the same initial Gaussian landscape.

The contrast is between what the receiving enclosure counts and which earlier multiplicity a description elects to carry. **The prior count cannot be attached as an extra weight to the new unit while retaining the same recurrence theorem.**

## 198.9 Numerical and finite comparison checks

The accompanying checks count integer imbalance labels by the binomial ratio, not by testing membership in a preassigned geometric disk. For rational thresholds they compare integer binomial products exactly; the large-resolution calculations use floating-point logarithms and integer lattice counts. Shell measures use finite differences with widths tending to zero. The following are dimensionless values at $s=1$:

| $m$ | Two-direction count | Circumference estimate | Three-direction count | Surface estimate |
|---:|---:|---:|---:|---:|
| 64 | 3.078125 | 6.540738 | 4.119141 | 13.048330 |
| 256 | 3.113281 | 6.187500 | 4.169189 | 12.589844 |
| 1024 | 3.133789 | 6.165087 | 4.182892 | 12.572897 |
| 4096 | 3.137939 | 6.281250 | 4.188221 | 12.583496 |
| 16384 | 3.139221 | 6.256238 | 4.187958 | 12.570880 |
| Limit | 3.141593 | 6.283185 | 4.188790 | 12.566371 |

Finite shell estimates need not converge monotonically. The code independently compared expanded and symmetry-compressed exact integer counts in 120 small-domain tests. For the phase experiment it estimates the half-reference shell count from the same two-direction threshold count, sets the number of equally spaced phase labels using common resolution, and assigns each label the lattice count up to floating-point comparisons at the threshold $a(1-e\cos E)$. There are 16 scale/eccentricity combinations at each resolution.

| $m$ | Max. normalized timing error | Max. total relative error vs. (198.21) | Max. spread across eccentricities / mean |
|---:|---:|---:|---:|
| 256 | 0.00151742 | 0.0466471 | 0.0113546 |
| 1024 | 0.000377665 | 0.0176749 | 0.00261389 |
| 4096 | 0.0000985273 | 0.00610978 | 0.00136893 |
| 16384 | 0.0000249405 | 0.00603248 | 0.000786193 |

For $e=0.8$, replacing the receiving count by the inherited weight $1-e^{-s}$ changes the normalized timing by approximately 0.004838, 0.042124 and 0.100036 at $a=0.1,1,4$, respectively. These are errors of the mathematical counter-comparison, not discrepancies measured in planetary orbits.

## 198.10 Area before radius

I have used the same primitive symmetric binary comparison to define a Gaussian limit, threshold counts, shell counts, and the conditional areas of a quadratic closure. The new comparison makes distinctions that were multiplicities at one boundary count as one at the next. The spherical and circular constants then arise as dimensionless measures; the Keplerian recurrence is admitted by a particular complete shell–area comparison. Not every multiplicity has these symmetries, and not every phase count has this closure.

The result does not make geometry the organizing agent, nor does it assign the direction or duration of a physical realization without a sustaining background. It identifies the additional comparisons under which one geometry and one recurrence can be read from the same underlying multiplicity.

**π need not begin as the ratio of a circumference to its diameter. It can be read as the area of a symmetric two-direction multiplicity landscape. Area comes before radius because enclosing multiplicity comes before the distinctions through which it is realized.**

### References and formal verification

[1] J. Wallis, *Arithmetica Infinitorum* (1656); the classical Wallis product. Equations (198.1)–(198.10) give the specific count-to-continuum argument here.

R²D Part I (September 25, 2026); [Addendum 40](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-040-keplerian-closure-occurs-before-gravitational-force.html), [Addendum 158](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html), [Addendum 167](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-167-multiplicity-before-geometry.html), [Addendum 184](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-184-area-before-radius-in-mathematics-and-physics.html), and [Addendum 189](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-189-entropy-as-squared-length.html).

The accompanying Lean development contains 54 named theorems. It formalizes the native fiber and conditional counts, factorial and adjacent-ratio identities, the logarithmic telescope and tail bound, both binomial/Wallis limits, the Gamma layer integral and coefficients, shell derivatives, redistribution linearity, the dimensional selection, inherited-weight nonadditivity, antipodal identification, oriented area pairing, Kepler anomaly integration, and the conditional shell–area scale relationship. The count-to-continuum threshold convergence and product/layer-measure identification in Theorems 198.1–198.2 are proved in the manuscript, not mechanized end-to-end. The proof guide, independent checks and axiom audit specify the verification scope.
