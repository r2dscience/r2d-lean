---
r2d_id: "addendum-219"
title: "R²D Addendum 219 — What Does the Magic Angle Count?"
subtitle: "Simultaneous distinguishability within one enclosing multiplicity"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 219
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-27"
promotion_basis: "explicit_author_authorization_2026-12-27"
date: "2026-12-27"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 27, 2026  
**Status:** Author-approved for canon publication

## Abstract

Let an enclosing multiplicity be partitioned into $n$ nonempty contributions. A second classification determines which entries agree across two copies of the multiplicity. The resulting pair counts impose a sharp bound on the simultaneous distinguishability of the contributions from the whole. In the inner product defined by agreement, at least one contribution makes an angle no greater than $\arccos(1/\sqrt n)$ with the enclosing One. All contributions attain this bound together precisely when they have equal internal agreement counts and no two contributions share a readable label.

For three contributions the limiting angle is $54.7356^\circ$. Equality of the three angles alone allows smaller values, including zero. Under cyclic replacement, the ratio of agreement between successive contributions to agreement within one contribution is exactly the second Legendre polynomial evaluated at the cosine of the angle between the contribution and the whole. This identity connects the agreement counts of Addenda 213 and 215 to the angular factor of a rank-two physical comparison. Electron spin resonance and the lunar tides of Addendum 218 illustrate the additional conditions required to infer a count relation from a physical zero.

## 219.1. Enclosing classification and agreement

In R²D the enclosing boundary specifies both the domain of compatible realizations and the distinctions that survive their replacement. Two classifications of the same domain enter the present comparison. One identifies the contribution to which an entry belongs. The other identifies the label retained when contributions are compared.

**Definition 219.1 (Contribution profile).** Let $U$ be a finite nonempty domain of compatible realizations. Let $\rho:U\to\{1,\ldots,n\}$ be surjective and let $\pi:U\to L$ assign a readable label from a finite set $L$. Define

$$
U_i=\rho^{-1}(i),\qquad
v_i(\ell)=|U_i\cap\pi^{-1}(\ell)|,\qquad
s(\ell)=|\pi^{-1}(\ell)|=\sum_{i=1}^n v_i(\ell).
\qquad (219.1)
$$

The last equality counts an existing partition of $U$. The identity of the One and the admissible partition are specified before the sum is formed. The sets $U_i$ are disjoint by definition. Their sets of readable labels $\pi(U_i)$ may overlap.

The entries here enumerate possibilities. Substitution of an occurrence record gives the corresponding record counts. The conditions under which occurrence proportions recover multiplicity proportions are treated in [Addendum 207, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md#L43-L67) and [Addendum 214, §§14–15](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md#L259-L286).

## 219.2. The finite agreement bound

**Definition 219.2 (Ordered agreement).** Admit every ordered pair from two copies of $U$. A pair agrees when both entries have the same $\pi$ label. For profiles $v,w$ the number of agreements is

$$
A(v,w)=\sum_{\ell\in L}v(\ell)w(\ell).
\qquad (219.2)
$$

This is the ordered-pair comparison of [Addendum 213, §9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md#L168-L199). The first and second entries may be copies of the same realization. Put

$$
Q_i=A(v_i,v_i),\qquad C_{ij}=A(v_i,v_j)\quad(i\ne j),
\qquad B_i=A(v_i,s),\qquad T=A(s,s).
\qquad (219.3)
$$

Thus $Q_i$ counts agreements internal to contribution $i$. The count $B_i$ retains the origin of the first entry and allows the second entry to belong to any contribution. Partitioning the second entries, then the first, gives

$$
B_i=Q_i+\sum_{j\ne i} C_{ij}\ge Q_i>0,\qquad
\sum_i B_i=T.
\qquad (219.4)
$$

**Lemma 219.1 (Normalized agreement).** The fraction $r_i=B_i^2/(Q_iT)$ satisfies

$$
\frac{B_i}{T}\le r_i\le 1.
\qquad (219.5)
$$

Equality on the left holds precisely when contribution $i$ shares no label with another contribution. Equality on the right holds precisely when $v_i$ is proportional to $s$.

**Proof.** The lower inequality follows from $B_i\ge Q_i$. Equality requires $B_i=Q_i$. Each summand in the cross-agreement count is nonnegative, so this occurs exactly when $\pi(U_i)\cap\pi(U_j)$ is empty for every $j\ne i$. For the upper inequality expand

$$
2(Q_iT-B_i^2)=
\sum_{\ell,m\in L}
\big[v_i(\ell)s(m)-v_i(m)s(\ell)\big]^2.
\qquad (219.6)
$$

All terms vanish precisely when the two nonzero profiles are proportional. $\square$

**Theorem 219.1 (Simultaneous agreement bound).** For any such partition,

$$
\boxed{\displaystyle \max_i r_i\ge\frac1n.}
\qquad (219.7)
$$

Equality holds if and only if

$$
C_{ij}=0\quad(i\ne j),\qquad Q_1=\cdots=Q_n=T/n.
\qquad (219.8)
$$

**Proof.** By (219.4) and (219.5), $\sum_i r_i\ge\sum_i B_i/T=1$. If every $r_i\le 1/n$, all $r_i$ must equal $1/n$ and every lower bound in (219.5) must be attained. Hence $Q_i=B_i=T/n$. Conversely, (219.8) gives $r_i=1/n$ for every $i$. $\square$

## 219.3. Angular representation and attainment

Extend the pairing (219.2) to the real span of the label profiles. Its coordinate representation is the Euclidean inner product. The angle $\theta_i$ of contribution $i$ relative to the whole is then fixed by

$$
\cos\theta_i=\frac{B_i}{\sqrt{Q_iT}},\qquad
0\le\theta_i<\frac{\pi}{2}.
\qquad (219.9)
$$

The choice of the quadratic comparison is explicit in (219.2). [Addendum 204, §§9–10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L289-L355) gives conditions under which separate replacement and recombination require a quadratic count. The present argument starts with ordered agreement and requires no prior spatial orientation.

**Definition 219.3 (Simultaneous distinguishability).** Relative to the agreement comparison, define the simultaneous angular distinguishability of a partition as $\min_i\theta_i$. This measures the separation of the least separated contribution from the whole. It is invariant under a common relabeling of the profiles. Two proportional profiles give the same direction.

**Corollary 219.1.1 (Sharp angular bound).** The smallest of the $n$ angles relative to the One satisfies

$$
\boxed{\displaystyle
\min_i\theta_i\le\theta_*(n),\qquad
\theta_*(n)=\arccos\frac1{\sqrt n}.}
\qquad (219.10)
$$

Equality holds if and only if (219.8) is satisfied. In that case, every $\theta_i$ equals $\theta_*(n)$.

**Proof.** On the stated interval $\cos^2\theta$ decreases strictly. Apply Theorem 219.1. For any positive integer $n$, give each part one entry carrying a distinct label. Then $Q_i=B_i=1$ and $T=n$. This realizes the bound. A fixed classification may preclude attainment. In particular it must supply at least $n$ occupied labels for $n$ disjoint nonempty supports. $\square$

| Number of contributions | Squared projection at equality | Common angle to the One |
|:---:|:---:|---:|
| $2$ | $1/2$ | $45^\circ$ |
| $3$ | $1/3$ | $54.7356^\circ$ |
| $4$ | $1/4$ | $60^\circ$ |
| $5$ | $1/5$ | $63.4349^\circ$ |

For three contributions the equality condition gives three mutually perpendicular profiles of equal norm. The whole lies along their common diagonal. Each part makes the magic angle with that diagonal and a right angle with each of the other parts.

Equal cardinality alone is insufficient. Two entries with the same label give four internal agreements. Two entries with distinct labels give two. Conversely, two entries with one label and four entries with four distinct labels both give four agreements. The equality in (219.8) refers to the comparison retained by the enclosing boundary.

## 219.4. Cyclic replacement and the second Legendre polynomial

Consider three labels and three profiles related by a cyclic permutation,

$$
v_1=(a,b,c),\qquad v_2=(c,a,b),\qquad v_3=(b,c,a),
\qquad (219.11)
$$

where $a,b,c$ are nonnegative integers and $K=a+b+c>0$. The whole has profile $s=(K,K,K)$. Every internal comparison gives $Q$ and every comparison of different contributions gives $C$, with

$$
Q=a^2+b^2+c^2,\qquad C=ab+bc+ca,\qquad K^2=Q+2C.
\qquad (219.12)
$$

**Theorem 219.2 (Cyclic agreement identity).** For the three equal reference cells of (219.11), let $\beta_3$ be the effective fraction of [Addendum 215, equation (215.7)](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md#L89-L121). The common angle $\theta$ to the whole satisfies

$$
\beta_3=\frac{K^2}{3Q}=\cos^2\theta,\qquad
\boxed{\displaystyle P_2(\cos\theta)=
\frac{3\cos^2\theta-1}{2}=\frac{C}{Q}.}
\qquad (219.13)
$$

**Proof.** The three shares in the reference comparison are $a/K,b/K,c/K$. Their squared sum is $Q/K^2$. Thus the effective fraction is $K^2/(3Q)$. Each $B_i=K^2$ and $T=3K^2$. Substitution into (219.9) gives the same fraction. The last equality follows from (219.12). $\square$

The polynomial therefore gives the agreement count after a cyclic shift relative to the unshifted count. A shift through the last position returns to the first. The two nonzero cyclic shifts give the same count. Equations (213.8)–(213.9) treat shifts on a finite interval, with zero weight outside it.

In the normalization of Addendum 213 the central height is set to one. The three cyclic heights are then $C/Q,1,C/Q$. Their sum, the effective number of cells, is $1+2C/Q=3\beta_3$. At the magic angle this area consists of the central cell alone.

The endpoints follow directly from

$$
2(Q-C)=(a-b)^2+(b-c)^2+(c-a)^2.
\qquad (219.14)
$$

Thus $C=Q$ exactly when $a=b=c$. Every contribution then has the same profile and $\theta=0$. At the opposite endpoint $C=0$ exactly when only one of $a,b,c$ is positive. Successive profiles then have disjoint support and $\theta=\theta_*(3)$.

The three internal agreement counts remain equal throughout this family. Equality of the entries *within* one profile has a different consequence. It makes all three profiles identical under cyclic replacement and yields the smallest possible angle.

**Corollary 219.2.1 (Distinguishability of successive contributions).** In the cyclic comparison the angle $\varphi$ between two successive profiles and the angle $\theta$ of either profile to the whole satisfy $\cos\varphi=P_2(\cos\theta)$.

**Proof.** The profiles have equal squared norm $Q$ and mutual agreement $C$. Consequently $\cos\varphi=C/Q$. Apply (219.13). $\square$

The angular construction gives the same identity. Cyclic permutation fixes the diagonal and rotates its perpendicular plane through $120^\circ$. The axial components of two successive unit profiles contribute $\cos^2\theta$ to their inner product. The transverse components contribute $\sin^2\theta\cos120^\circ$. Their sum is $P_2(\cos\theta)$. At the limit $\varphi=90^\circ$, the angle to the whole is $\theta=54.7356^\circ$.

## 219.5. Invariance of the marginal counts

The following comparisons preserve all three part sizes and all three label totals. Each row of the table specifies a complete partition into three contributions.

| Partition | $v_1$ | $v_2$ | $v_3$ | $s$ |
|:---:|:---:|:---:|:---:|:---:|
| I | $(12,0,0)$ | $(0,12,0)$ | $(0,0,12)$ | $(12,12,12)$ |
| II | $(8,4,0)$ | $(0,8,4)$ | $(4,0,8)$ | $(12,12,12)$ |
| III | $(4,4,4)$ | $(4,4,4)$ | $(4,4,4)$ | $(12,12,12)$ |

The total agreement of the whole is $T=432$. Exactly $B_i=144$ agreeing pairs begin in each contribution. The assignment of the second entry distinguishes the three partitions.

| Partition | $Q$ | $C$ | $C/Q$ | $\beta_3$ | $\theta$ |
|:---:|---:|---:|:---:|:---:|---:|
| I | $144$ | $0$ | $0$ | $1/3$ | $54.7356^\circ$ |
| II | $80$ | $32$ | $2/5$ | $3/5$ | $39.2315^\circ$ |
| III | $48$ | $48$ | $1$ | $1$ | $0^\circ$ |

For partition II, $80$ agreements retain the original part, $32$ are recovered in the next part and $32$ in the preceding part. Their sum is $144$. In partition I all $144$ retain the original part. In partition III each possible origin of the second entry contributes equally.

In all three partitions the contributions are equally distinguishable from the whole in the sense that $\theta_1=\theta_2=\theta_3$. Only partition I attains the simultaneous bound. Partition III gives the limiting case in which the label of an entry supplies no distinction among its three possible origins.

**Corollary 219.2.2 (Loss of correspondence).** The part totals, the label totals and the counts $B_i$ together do not determine the angular comparison. Under the cyclic hypothesis, any one internal count $Q_i$ in addition to the totals determines it.

**Proof.** The first assertion follows from the three partitions. For the second, $K$ is known and (219.13) determines $\cos^2\theta$ from $Q_i$. $\square$

This is the same distinction between marginal counts and retained correspondence that occurs in [Addendum 214, §4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md#L78-L86) and [Addendum 218, §9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-218-when-the-moon-returns.md#L328-L371). An observation that retains the origin of only one member of an agreeing pair loses the distinction required here.

## 219.6. Physical interpretation of an angular zero

A physical application must specify which measured quantity realizes the quadratic comparison. In electron spin resonance, for an isolated spin pair in the weak dipolar coupling regime, the angular frequency in the point-dipole approximation has the form [1, Eq. (3)]

$$
\omega_{\mathrm{dip}}=\frac{D}{r^3}(1-3\cos^2\vartheta)
=-\frac{2D}{r^3}P_2(\cos\vartheta).
\qquad (219.15)
$$

Here $\vartheta$ is the angle between the interspin vector and the magnetic field. For a nonzero coupling coefficient the angular zero fixes one squared projection at $1/3$. The separate transverse projections remain undetermined.

**Proposition 219.3 (Three orthogonal readings).** Let $p_i$ be the squared direction cosines of one unit vector relative to an orthonormal frame. Set $D_i=1-3p_i$. Then

$$
\sum_i D_i=0,\qquad
\frac13\sum_i D_i^2=3\sum_i p_i^2-1
=3\sum_i(p_i-1/3)^2.
\qquad (219.16)
$$

The mean square vanishes if and only if $p_1=p_2=p_3=1/3$.

**Proof.** Expand the squares using $\sum_i p_i=1$. Each squared deviation is nonnegative. $\square$

For the shares $(1/3,1/3,1/3)$ and $(2/3,0,1/3)$ the third reading vanishes in both cases. The corresponding mean squares are $0$ and $2/3$. Consequently, cancellation in one direction and cancellation in all three directions are experimentally distinct conditions. The $p_i$ in (219.16) are projections onto physical axes. The entries of a single row in (219.11) are counts of labels. An identification of these two classifications requires an independent physical calibration.

[Addendum 106, §§5–6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-106-angular-momentum-and-nuclear-spectroscopy-as-boundary-relative-count-projections.md#L315-L449) gives a different counting realization of a rank-two zero. Five positive and one negative binary peer give ten like pairs and five unlike pairs. For $I=3$ and $m=2$ the centered count $3m^2-I(I+1)$ vanishes. This calculation uses unordered pairs of distinct peers. Its zero is compatible with nonzero counts in both classes.

The restriction to nonnegative profiles is essential to Theorem 219.1. The signed profile $(2,2,-1)$ has $ab+bc+ca=0$ with every product nonzero. In addition, $C/Q$ in (219.13) is nonnegative, whereas $P_2(0)=-1/2$. The cyclic count represents the angular interval from zero to the magic angle. Extending it to the full signed physical response requires further structure.

## 219.7. Orbital form and the partition of tidal dissipation

The lunar comparison distinguishes the angular zero of one constituent from the preservation of orbital form by several constituents. Retain the fixed-state calibration of [Addendum 218, §§7–11](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-218-when-the-moon-returns.md#L258-L454). In this section $a$ denotes the lunar semimajor axis, $e$ the eccentricity and $\beta=\sqrt{1-e^2}$ the area of the ellipse relative to its auxiliary circle. The three-cell fraction $\beta_3$ in (219.13) belongs to a separate classification.

For $0<e<1$, the secular rates of each retained term in [2, Eqs. (31)–(34)] satisfy

$$
\dot e_j=K_e(\beta-h_j)\dot a_j,\qquad
K_e=\frac{S_E}{S_A}\frac{\beta}{2ae}>0,\qquad
h_j=\frac{j_W}{j_M}.
\qquad (219.17)
$$

The positive corrections $S_E$ and $S_A$ are defined in [2, Eqs. (34) and (21)]. In the orbital argument $j_M$ counts monthly angles and $j_W$ records dependence on the argument of perigee. The common response strength cancels on division of the two rates. The undivided relation includes the case of zero response. Table 1 of [2] supplies the following integers.

| Constituent | $j_M$ | $j_W$ | $h_j$ | Contribution to $\dot a$ |
|:---|---:|---:|:---:|---:|
| Fortnightly $M_f$ | 2 | 2 | $1$ | $-F$ |
| Monthly $M_m$ | 1 | 0 | $0$ | $-M$ |
| Semidiurnal $N_2$ | 3 | 2 | $2/3$ | $N$ |
| Diurnal $Q_1$ | 3 | 2 | $2/3$ | $Q'$ |

All four magnitudes are nonnegative. For the two long-period terms, comparison of (23) and (31) in [2] gives $P_f=gF$ and $P_m=gM$, where $g=G_N M_E M_M/(2a^2)$. For $q=F+M>0$, the fortnightly share $x$ of inward change therefore equals its share of dissipated power,

$$
x=\frac Fq=\frac{P_f}{P_f+P_m}.
\qquad (219.18)
$$

**Proposition 219.4 (Two conditions for preservation of form).** The inward pair alone preserves eccentricity precisely when $x=\beta$. Under the additional matching condition $N+Q'=q$, the four terms preserve eccentricity precisely when $x=2/3$.

**Proof.** Summing the first two rows of (219.17) gives $\dot e_{\mathrm{in}}=K_e q(x-\beta)$. The matched outward contribution is $K_e q(\beta-2/3)$. Consequently,

$$
\boxed{\dot e_{\mathrm{in}}=K_e q(x-\beta),\qquad
\dot e_{\mathrm{matched}}=K_e q(x-2/3).}
\qquad (219.19)
$$

The total rate of change of the semimajor axis is $-q$ in the first comparison and zero in the second. $\square$

The equal values of $h_j$ for $N_2$ and $Q_1$ explain why only their sum enters (219.19). Transferring a fixed amount of outward rate between them preserves both orbital readings whenever the resulting rates are admissible. A measurement that distinguishes the two tidal bands retains a further correspondence, as in Addendum 218. The four-term comparison here includes the two long-period tides in place of $M_2$ and $O_1$.

## 219.8. The monthly angular zero and the two balance conditions

Let $\varepsilon$ be the obliquity of Earth relative to the ecliptic and let $u=\sin^2\varepsilon$. The two angular amplitudes in [2, Eq. (24)] contain the factors

$$
M_f:\quad u,\qquad
M_m:\quad 1-\frac32u=P_2(\cos\varepsilon).
\qquad (219.20)
$$

For positive remaining coefficients the magic angle eliminates the monthly term while the fortnightly term remains active. It follows that $x=1$. By (219.19),

$$
\dot e_{\mathrm{in}}=K_e q(1-\beta)>0,\qquad
\dot e_{\mathrm{matched}}=\frac13 K_e q>0.
\qquad (219.21)
$$

The value $2/3$ in the angular condition is a squared transverse projection. The value $2/3$ in the matched orbital condition is the ratio $j_W/j_M$ of the two outward constituents. Equations (219.20) and (219.21) distinguish these readings at the same obliquity.

For a numerical comparison let $i$ denote lunar inclination to the ecliptic. Keep the eccentricity orders displayed in [2, Eq. (24)] and define

$$
\begin{aligned}
A_f&=\frac{3(1+\cos i)^2}{8}
\left(1-\frac{5e^2}{2}+\frac{13e^4}{16}\right),\\
A_m&=2\left(1-\frac32\sin^2 i\right)
\left(\frac{3e}{2}+\frac{27e^3}{16}\right).
\end{aligned}
\qquad (219.22)
$$

Let $D_r$ be the ratio of the combined solid-Earth and ocean dissipative responses at the fortnightly and monthly frequencies. In common power units the two terms are $2D_r A_f^2u^2$ and $A_m^2(1-3u/2)^2$. The factor of two follows from $j_M$ in [2, Eq. (23)]. For $A_f,A_m,D_r>0$ and $0<h\le1$, solving $x=h$ on $0\le u\le2/3$ gives

$$
u_h=\left[\frac32+\frac{A_f}{A_m}
\sqrt{\frac{2D_r(1-h)}{h}}\right]^{-1}.
\qquad (219.23)
$$

Using $e=0.0549$, $i=0.0898$ radians and $D_r=(0.0021+0.0098)/(0.0024+0.0066)$ from [2, Tables 4–5] gives the following first crossings.

| Condition | Required $x$ | Obliquity |
|:---|:---:|---:|
| Matched rates preserve size and form | $2/3$ | $16.82^\circ$ |
| Inward pair preserves form | $\beta$ | $43.98^\circ$ |
| Monthly angular amplitude vanishes | $1$ | $54.74^\circ$ |

These are controlled comparisons at fixed $e$, $i$ and $D_r$. The first additionally prescribes equal inward and outward rates. The table makes no assertion that the present Earth–Moon system satisfies that constraint. The net evolution of the orbit includes other tidal contributions.

## 219.9. Conclusion

The magic angle is the largest common angular separation of three nonnegative count profiles from the profile of their enclosing One. The three contributions attain it together precisely when each accounts for one third of all ordered agreements and every agreeing pair belongs to a single contribution. In the cyclic comparison the second Legendre polynomial measures the fraction of internal agreement retained on replacement by the next contribution.

The order of the construction is significant. The two classifications of $U$ determine the agreements. The agreements determine the normalized projections. The angular representation assigns $54.7356^\circ$ to the limiting three-part comparison.

A vanishing measured contrast fixes one relation among its contributions. That relation can hold by cancellation even when every contribution is present. Establishing simultaneous distinguishability requires the other comparisons retained in Theorem 219.1. In the lunar application the monthly angular zero leaves a nonzero change in orbital form. The identification of the enclosing gravitational occurrence in (218.31) remains a separate physical question.

## References

1. L. Fábregas-Ibáñez, M. H. Tessmer, G. Jeschke and S. Stoll. [Dipolar pathways in dipolar EPR spectroscopy](https://doi.org/10.1039/D1CP03305K). *Physical Chemistry Chemical Physics* **24** (2022), 2504–2520. See [equation (3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8920025/).
2. H. Daher et al. [Long-Term Earth-Moon Evolution With High-Level Orbit and Ocean Tide Models](https://doi.org/10.1029/2021JE006875). *Journal of Geophysical Research: Planets* **126** (2021), e2021JE006875. See [Table 1](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=8), [equations (20)–(34)](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=17) and [Tables 4–6](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=23).

## Formal verification

The eight modules of the accompanying Lean 4.19.0 project verify the passage from an enclosing catalogue to its contribution profiles, the Cauchy–Schwarz bound and equality criterion, the simultaneous bound for every positive number of contributions, its equality conditions and attainment. The cyclic identity, the three partitions, the signed counterexample and the directional contrasts are checked with denominators cleared. The tidal proofs establish the algebraic balance conditions and the signs at the angular zero under the stated calibration.

| Result | Lean modules |
|:---|:---|
| Classification, agreement and projection bounds | Profiles, Schwarz |
| Simultaneous bound, equality and attainment | Bound, Simultaneous, Attainment |
| Cyclic replacement and fixed marginal counts | Cyclic |
| Orthogonal contrasts and binary pair counts | Contrast |
| Orbital balances and the monthly zero | Tides |

The passage from squared projections to angles, the identification of the physical response factors and the numerical evaluation of trigonometric functions are developed separately. The verification package includes the proof correspondence, the axiom audit and reproducible numerical checks.

