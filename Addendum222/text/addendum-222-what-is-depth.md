---
r2d_id: "addendum-222"
title: "R²D Addendum 222 — What Is Depth?"
subtitle: "Correspondence under changes of spatial reference"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 222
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

Two occupied forms can agree in every separate count of a projection and differ in the correspondence of their entries. For the minimum joint classification of [Addendum 221](../../Addendum221/text/addendum-221-why-three-dimensions.md), the counts consistent with two fixed margins differ by a single integer exchange. In the balanced catalogue the multiplicity of a specified division determines the absolute value of the omitted coordinate. An oriented comparison recovers its sign. The difference between two projected counts, at thresholds supplied by the complete comparison, gives the square of the omitted coordinate in the area limit.

The physical application considers a fixed set of points under calibrated changes of viewpoint. Three exact images determine the second moment of inverse depth without requiring identification of the individual points. No prescribed finite list of views recovers the depths of all finite scenes of unrestricted size. Conversely, for any two given finite endpoint images a suitable third viewpoint determines every pairing count. The distinction lies in which changes of reference and which resolving power the enclosing comparison admits.

## 222.1. Correspondence in an enclosing classification

In R²D the enclosing One specifies the compatible joint answers, which readings refer to the same occurrence and which distinctions survive replacement. A change of reference can preserve the occupied form while changing the classification through which it is read.

**Definition 222.1 (Agreement under changes of reference).** Let $\mathcal S$ be the domain of admitted forms, $p$ the present reading and $\mathcal T$ a family of changes of reference on $\mathcal S$ containing the identity. Define

$$
s\sim s' \quad\Longleftrightarrow\quad
p(Ts)=p(Ts')\quad\text{for every }T\in\mathcal T .
\qquad (222.1)
$$

If $\mathcal T$ is closed under composition, (222.1) is the coarsest equivalence preserving $p$ and stable under every admitted change. Indeed, agreement after a change $U$ follows by applying (222.1) to every $TU$. Conversely, a stable equivalence preserving $p$ preserves every $p\circ T$. This is the continuation criterion of [Addendum 217, §§3–4](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-217-what-must-different-intelligences-agree-upon.md#L57-L84).

A further reading $g$ is recoverable from $p$ alone exactly when it is constant on each class of equal present readings. In particular, if $p(s)=p(s')$ and $p(Ts)\ne p(Ts')$, the new reading requires access to a distinction retained in the enclosing comparison.

## 222.2. The exchange at fixed margins

Let $a,b,c,d$ be the nonnegative integer counts of $00,01,10,11$, respectively. Write

$$
N=a+b+c+d,\quad P=a+b,\quad Q=a+c,\quad H=a+d.
\qquad (222.2)
$$

The first projection retains $N,P,Q$. The count $H$ requires both answers at the same occurrence.

**Proposition 222.1 (Complete exchange).** The nonnegative tables at fixed $N,P,Q$ are exactly

$$
\begin{aligned}
&(a+k,b-k,c-k,d+k),\\
&-\min(a,d)\le k\le\min(b,c),\qquad k\in\mathbb Z .
\end{aligned}
\qquad (222.3)
$$

An additional linear count with cell weights $g_{ij}$ changes by $k\Delta g$, where

$$
\Delta g=g_{00}-g_{01}-g_{10}+g_{11}.
\qquad (222.4)
$$

On a class containing at least two tables the additional count distinguishes every table if $\Delta g\ne0$ and identifies them all if $\Delta g=0$.

**Proof.** Increasing $a$ by $k$ fixes the changes in $b,c$ by the two margins and in $d$ by the fixed total. Nonnegativity gives (222.3). Substitution gives (222.4). $\square$

The exchange changes $H$ by $2k$. Reversing the second answer whenever the first is one exchanges $10$ with $11$. The separate readings then become $P,H$. Together the two projections give

$$
2a=P+Q+H-N,\quad b=P-a,\quad c=Q-a,\quad d=H-a.
\qquad (222.5)
$$

There are three partitions of the four cells into two pairs. Two are read by $P,Q$ and one by $H$. Of the 24 permutations, eight preserve the partition read by $H$, allowing its two classes to exchange places. There are two orders of the classes and two orders within each. Each of the remaining sixteen makes $H$ or its complement a separate reading. The distinction lost in one projection can therefore be a margin in another. The exchange also occurs in the orbital comparison of [Addendum 218, §9](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-218-when-the-moon-returns.md#L328-L370).

## 222.3. Multiplicity of a specified division

Let $m$ be a positive integer. The balanced catalogue of [Addendum 221, §221.5](../../Addendum221/text/addendum-221-why-three-dimensions.md) contains $2m$ occurrences of each of the four joint answers in $8m$ distinguishable places. All arrangements with these totals are admitted. The multiplicity of the whole is $(8m)!/((2m)!)^4$. Divide the places into two specified halves of equal size. The two count vectors are $E+h$ and $E-h$ with $E=(m,m,m,m)$, $\sum_i h_i=0$ and $|h_i|\le m$. Put

$$
x=h_0+h_1,\qquad y=h_0+h_2,\qquad z=h_0+h_3.
\qquad (222.6)
$$

These are the deviations of $P,Q,H$ in the first half from $2m$. The inverse has $2h_0=x+y+z$ and $(h_1,h_2,h_3)=(x,y,z)-h_0(1,1,1)$. The four bounds on the $h_i$ and their negatives exhaust the eight signed sums of $x,y,z$. Thus the exact domain is

$$
|x|+|y|+|z|\le2m,\qquad x+y+z\equiv0\pmod 2.
\qquad (222.7)
$$

For each permitted pair $x,y$ there are $w+1$ admissible tables, with $z=-w,-w+2,\ldots,w$ and $w=2m-|x|-|y|$.

**Theorem 222.1 (Unsigned and oriented multiplicities).** At fixed $m,x,y$ the number of arrangements supplying a specified division is

$$
W_m(x,y,z)=\frac{((4m)!)^2}{\prod_{i=0}^3(m+h_i)!(m-h_i)!}.
\qquad (222.8)
$$

It determines $|z|$ exactly. With $W(z)=W_m(x,y,z)$ extended by zero off the permitted set, the ordered pair $(W(z),W(z-2))$ determines $z$.

**Proof.** Count the arrangements of each specified half independently. Put $G(a)=(m+a)!(m-a)!$. The denominator in (222.8) is a product of two factors of the form $G(a)G(b')$, where $a=(z+u)/2$, $b'=(z-u)/2$ and $u$ takes the values $x+y,x-y$. Each factor is even in $z$. For $z\ge0$ an admissible step of two multiplies each factor by

$$
\frac{(m+a+1)(m+b'+1)}{(m-a)(m-b')}>1.
\qquad (222.9)
$$

Each numerator factor exceeds the opposite denominator factor by $z+1$. Consequently $W$ decreases strictly with $|z|$. For admissible $z>0$, $W(z-2)>W(z+2)$, including the outer endpoint. Since $W(-z-2)=W(z+2)$, the second reading separates the two possible signs. $\square$

The number of admissible tables follows from $x,y$. The multiplicity of the occupied division requires its own threshold. The first count alone leaves the occupied division unresolved.

## 222.4. Projected area and the omitted coordinate

The receiving boundary counts a projected answer once whenever at least one completion satisfies the specified multiplicity threshold, as in [Addendum 199, §2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-199-what-does-pi-count-in-physics.md#L60-L102). Let $J_m(x,y,z)$ count the distinct pairs $(x',y')$ admitting some $z'$ with $W_m(x',y',z')\ge W_m(x,y,z)$.

**Theorem 222.2 (Excess of projected counts).** Consider a sequence of admissible triples with $(x,y,z)/\sqrt m\to(X,Y,Z)$. Let $z_0$ be an admissible value of least magnitude at the same $x,y$. Then

$$
\begin{aligned}
\lim_{m\to\infty}\frac{J_m(x,y,z)-1}{m}
  &=\pi(X^2+Y^2+Z^2),\\
\lim_{m\to\infty}\frac{J_m(x,y,z)-J_m(x,y,z_0)}{m}
  &=\pi Z^2.
\end{aligned}
\qquad (222.10)
$$

**Proof.** The logarithm of the peak multiplicity divided by (222.8) is the sum over the four cells of

$$
\log\frac{G(h_i)}{G(0)}
=\sum_{j=1}^{|h_i|}\log\frac{m+j}{m+1-j}
=\frac{h_i^2}{m}+O(m^{-1})
\qquad (222.11)
$$

uniformly for $|h_i|\le C\sqrt m$ with fixed $C$. Indeed the linear term of the summand is $(2j-1)/m$ and the remainder is $O(j/m^2+j^3/m^3)$ by expansion of the two logarithms. For the entire domain each summand is at least $(2j-1)/(2m)$ by $\log t\ge1-1/t$ for $t\ge1$. Thus a bounded logarithmic threshold restricts every contributing cell to $O(\sqrt m)$.

The inverse in §222.3 gives $\sum_i h_i^2=x^2+y^2+z^2$. Within the bounded scaled region every projected lattice pair has a completion of magnitude zero or one by parity for large $m$. By Theorem 222.1 this completion maximizes multiplicity there. Consequently, for any $\epsilon>0$, the scaled projected set lies inside the disk of squared radius $X^2+Y^2+Z^2+\epsilon$ and contains the lattice pairs in the disk with $\epsilon$ subtracted whenever its squared radius is positive. Each lattice square has area $1/m$. Taking limits and then $\epsilon\downarrow0$ gives the first equality. Applying it also to $z_0$ gives the second. $\square$

This is the area-before-radius construction for the omitted coordinate. An oriented second reading $(x,(3y+4z)/5)$ together with $(x,y)$ determines $z$ by subtraction. The identity $(3y+4z)^2+(-4y+3z)^2=25(y^2+z^2)$ preserves the calibrated comparison. Reversing both the tilt and $z$ leaves the reading unchanged.

Resolution enters even in a single projection. On (222.7) the pair $(x,(4m+1)y+z)$ distinguishes every triple, since one step in $y$ exceeds the width of the full range of $z$. After normalization of the second direction, distinguishing adjacent permitted $z$ at fixed $y$ requires resolving a separation $2/\sqrt{(4m+1)^2+1}$. The number of displayed coordinates alone cannot determine what has been lost.

## 222.5. Calibrated change of viewpoint

The previous construction assigns $Z$ to a scaled count. A distinct physical application assigns optical depth $Z_i>0$ to a stationary point. Take parallel pinhole cameras at separation $B>0$, with common focal length $f>0$ and horizontal image positions measured from their principal points [1]. Work on a single image line. Assume exact registration of the cameras, no occlusion and one counted mark per point in every image, including multiplicity at coincidence.

Let $L_i,R_i$ be the endpoint readings of point $i$. At baseline fraction $t$ the mark is

$$
u_i(t)=(1-t)L_i+tR_i=L_i-t d_i,\qquad
d_i=L_i-R_i=\frac{fB}{Z_i}.
\qquad (222.12)
$$

Each image retains the multiset of marks without their individual names. The projection law presupposes the spatial calibration. Equating optical depth with the count coordinate of (222.10) would require an additional correspondence.

**Theorem 222.3 (Inverse-depth moments).** Write $M_j(t)=\sum_i u_i(t)^j$. The endpoint images determine $\sum_i d_i=M_1(0)-M_1(1)$. One further image at $0<t<1$ determines

$$
\sum_i d_i^2=\frac{(1-t)M_2(0)+tM_2(1)-M_2(t)}{t(1-t)}.
\qquad (222.13)
$$

**Proof.** Subtract the square of each interpolated coordinate in (222.12) from the corresponding interpolation of the two squares. Each difference is $t(1-t)(L_i-R_i)^2$. Sum over the points. Each term on the right of (222.13) is readable in one image. $\square$

For $L_0<L_1$ and $R_0<R_1$ the cell weights $g_{ij}=(L_i-R_j)^2$ give $\Delta g=-2(L_1-L_0)(R_1-R_0)$. By Proposition 222.1 the three images therefore recover the full pairing table on these four cells.

For example, let the left image be $4,6$, the right image $0,2$ and $fB=12$ in consistent units. The partners are listed in the order of the left marks.

| Right partners | Disparities | Depths | Image at $t=1/4$ | $\sum_i d_i^2$ |
|:---|:---|:---|:---|---:|
| $0,2$ | $4,4$ | $3,3$ | $3,5$ | $32$ |
| $2,0$ | $2,6$ | $6,2$ | $3.5,4.5$ | $40$ |

Both mean disparities equal four. The disparity variances are zero and four. In terms of the agreement contrast $D=a-b-c+d$, the common margins give $\sum_i d_i^2=36-2D$.

The four-cell restriction is material. For left marks $7,8,9$ the right partners $(3,6,0)$ and $(6,0,3)$ give distinct disparity lists $(4,2,9)$ and $(1,8,6)$. Both yield the quarter image $(6,6.75,7.5)$ and the same sum of squared disparities, 101. Their half images are $(4.5,5,7)$ and $(4,6,6.5)$.

## 222.6. Fixed finite families of views

**Theorem 222.4 (Ambiguity of prescribed views).** At any $k\ge1$ distinct prescribed stations $t_1,\ldots,t_k$ two scenes of $2^{k-1}$ points each can have identical images at every station and different depth multisets. Any $k$ exact views determine the first $k-1$ positive moments of disparity. This guarantee is sharp for unrestricted scene size.

**Proof.** Choose $L_*$, $d_*>0$ and positive $b_j$. For each subset $S$ of the indices take

$$
\begin{aligned}
L_S&=L_*+\sum_{j\in S} b_jt_j,\qquad
d_S=d_*+\sum_{j\in S} b_j,\\
u_S(t)&=L_*-td_*+\sum_{j\in S}b_j(t_j-t).
\end{aligned}
\qquad (222.14)
$$

The physical point has depth $fB/d_S$ and horizontal coordinate $L_S B/d_S$. Separate the subsets by parity. At station $t_i$, toggling membership of $i$ preserves the mark and exchanges parity. Thus both images agree with multiplicity. The smallest disparity $d_*$ belongs only to the even scene. This is the alternating count of [Addendum 207](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-207-occupancy-before-observation.md#L172-L198) realized by a family of spatial projections.

For any scene, $M_j(t)$ has degree at most $j$ and leading coefficient at degree $j$ equal to $(-1)^j\sum_i d_i^j$. Interpolation proves the assertion for $j<k$. In (222.14) every term omitting some index cancels between the two parities. At degree $k$ the only surviving terms use all $k$ indices once. Hence

$$
M_k^{\text{even}}(t)-M_k^{\text{odd}}(t)
=k!\prod_{j=1}^k b_j(t-t_j).
\qquad (222.15)
$$

The leading coefficients differ. Every further distinct station separates these particular scenes. $\square$

## 222.7. Sufficient comparisons and resolving power

**Theorem 222.5 (Finite reconstruction).** For a scene of $N$ points any $N+1$ distinct exact views recover the multiset of pairs $(L_i,d_i)$. For given finite endpoint images, one additional viewpoint chosen after those images are known suffices.

**Proof.** The first assertion is an instance of the Rényi–Heppes projection theorem [2]. Fix a line $L_i-t d_i$ in one of two scenes with equal images. At every station it agrees with a line in the other scene. At least one of the $N$ other lines agrees twice and is therefore identical. Cancel one copy from both scenes and repeat.

For the second assertion let $\delta_L,\delta_R$ be the smallest positive spacings of the distinct marks and $W_R$ the range of the right marks. If one support is a singleton the table is already fixed. Otherwise choose

$$
t=\frac{\delta_L}{\delta_L+W_R+\delta_R}.
\qquad (222.16)
$$

Candidates sharing a left mark differ by at least $t\delta_R$. For different left marks the separation is at least $(1-t)\delta_L-tW_R=t\delta_R$. Thus every distinct pair predicts a distinct mark. The observed multiplicities recover the pairing counts. With exact endpoints a third-image error strictly less than $t\delta_R/2$ preserves unique decoding. $\square$

For left marks $5,6,9,10$ and right marks $0,1,2,3$, the sixteen possible pairs are separated by at least $1/5$ at $t=1/5$. The station and required precision depend on the admitted marks. Theorems 222.4 and 222.5 therefore distinguish a schedule fixed for all scenes from a schedule selected for one given pair of projections.

## 222.8. Correspondence at the next boundary

For one registered triple, $(x,y)$ and $(x,z)$ determine $(x,y,z)$. In a catalogue, multiple triples can carry the same $x$. Even all three coordinate projections can then fail to determine the joint assignment.

**Proposition 222.2 (Minimum ambiguity of three coordinate projections).** Four occurrences per catalogue are necessary and sufficient for two distinct triple multisets to give identical multisets in all three coordinate planes.

**Proof.** Cancel common triples. Choose $(a,b,c)$ in the first residual catalogue. The second requires $(a',b,c)$ with $a'\ne a$ and the corresponding single changes in each of the other two positions. Matching $(a',b)$ and $(a',c)$ back into the first catalogue requires two triples differing from $(a,b,c)$ precisely in positions one and three, and one and two. Using the second catalogue's change in position two also requires a triple differing in positions two and three. These give four distinct occurrences.

For sufficiency take the triples with coordinates $\pm2$. Divide them according to the sign of $xyz$. Each catalogue contains every two-coordinate answer once. The sums of $xyz$ are $32$ and $-32$. For $m\ge3$ all triples satisfy (222.7) and the absolute cell deviations are permutations of $(3,1,1,1)$. Even their individual multiplicities agree. The additional reading $x+y+z$ gives $(6,-2,-2,-2)$ and $(-6,2,2,2)$. $\square$

## 222.9. Conclusion

The enclosing multiplicity specifies which projections can belong to one occupied form. A depth distinction becomes measurable when that form constrains its readings under a calibrated change of reference. The balanced catalogue supplies an area comparison for squared depth. In the parallel camera realization the rate of change of an image position with baseline fraction gives $-fB/Z_i$. The calibration specifies the quantity measured in each case.

The conclusions concerning unlabelled images apply to the stipulated projection record. Occlusion, perspective, texture and other cues can supply further distinctions in human vision [3]. The counting criterion addresses the correspondence a reading preserves. It leaves the physiological realization open.

## References

1. A. Torralba, P. Isola and W. T. Freeman. [Stereo Vision](https://visionbook.mit.edu/3d_scene_understanding_stereo.html). *Foundations of Computer Vision*, Chapter 40.
2. D. Chafaï. [Random projections, marginals, and moments](https://djalil.chafai.net/docs/projections.pdf#page=7). Theorem 3.3.
3. M. Kalloniatis and C. Luu. [The Perception of Depth](https://www.ncbi.nlm.nih.gov/books/NBK11512/). *Webvision*.

## Formal verification

The eight Lean 4.19.0 modules contain 117 named theorems. Rational positions and stations in the integer comparisons are represented after clearing denominators.

| Result | Lean modules |
|:---|:---|
| Sufficiency, reclassification and the mixed coefficient | Replacement |
| Multiplicity at fixed margins and oriented recovery | Fiber |
| Registered comparisons, finite resolution and mirror ambiguity | Views |
| Disparity moments and the two finite examples | Stereo |
| Parity construction for finite lists of integer stations | Parallax |
| Reconstruction from more views than occurrences | Recovery |
| Choice of an additional station for integer endpoint marks | Adaptive |
| Minimum ambiguity and equal weighted projections | Matching |

The area limit, the general moment formula, the real spacing estimate and the physical interpretation are derived in the text.
