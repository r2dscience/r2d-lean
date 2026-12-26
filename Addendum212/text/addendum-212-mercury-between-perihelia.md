---
r2d_id: "addendum-212"
title: "R²D Addendum 212 — Mercury Between Perihelia"
subtitle: "What the outward crossing retains after the orbit is fitted"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 212
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-26"
promotion_basis: "explicit_author_authorization_2026-12-26"
date: "2026-12-26"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 26, 2026  
**Status:** Author-approved for canon publication

**I set aside twenty-eight measurements of Mercury on its way out from the Sun. I compared three radial calibrations. The same calibration won on all seven passages. I can improve on that calibration using the very same twenty-eight measurements. What did I change?**

## 212.1. Which return did I read?

On March 18, 2012, at 12:16:15 UTC, station 55 of the Deep Space Network received a radio signal from MESSENGER. By the time it arrived, Mercury had moved on. Which position of Mercury went with that reading?

There are three returns in this question. Mercury returns to perihelion. On the way out and again on the way in, it returns to a specified distance from the Sun. A radio signal sent from Earth returns to a station on Earth. Each return closes a different comparison.

In [Addendum 210, §§16–22](https://github.com/r2dscience/r2d-canon-publication/blob/ec83dd794d017c1a85432ca42ceb69e3a9435004/addenda/addendum-210-what-closes-at-perihelion.md) I gave an entire family of radial calibrations the same two turning distances. Every member gave the same perihelion advance. Halfway between the turns in radial phase, their accumulated angles differed most.

The station recorded an elapsed time. **How much of the distinction between those angles survived in the return of the signal?**

## 212.2. What was I counting at a shell?

Cover one label in a complete record. At shell $i$ let $W_i$ count the distinguishable surroundings left in view. Let $\Theta$ count the complete records and $n_i$ the labels available for completion. The mean number of compatible completions and the fraction of the available labels they occupy are

$$
K_i^{\rm cut}=\frac{\Theta}{W_i},\qquad
f_i=\frac{\Theta}{n_i W_i}.
\qquad (212.1)
$$

For example, let four surroundings each admit two completions from a list of four. They give eight complete records. Let each admit three. I still see four surroundings, but I now have twelve records. The completion fraction has changed from one half to three quarters.

A count of the visible surroundings alone leaves open how many labels can complete them. In [Addendum 208](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md) the enclosing comparison gives that fraction a physical reading. In 210 I used the clock and ruler to ask whether it stays constant across gravitational shells. Here I ask which changes in the fraction survive an astronomical measurement.

## 212.3. How can every advance agree?

Read the occupied area as $4\pi R^2$. Write $N$ for a supported clock rate relative to the common clock at infinity and $H\,dR$ for a proper radial step. Keep the static spherical representation, free geodesic motion, circular clock and completion calibration of 210. With $\mu_G=GM$ and $m=\mu_G/c^2$ they give

$$
N^2=1-\frac{2m}{R},\qquad C=NH=\frac{f}{f_\infty}.
\qquad (212.2)
$$

Reciprocity means $C=1$. The enclosing fraction then has one value across the shells. The identification in (212.2) is the physical premise connecting (212.1) to this orbital comparison.

Let $R_p<R_a$ be the two turning radii. Put

$$
p=\frac{2R_pR_a}{R_p+R_a},\quad e=\frac{R_a-R_p}{R_a+R_p},
\quad x=\frac{m}{p},\quad q=e\cos\chi,\quad R=\frac{p}{1+q}.
\qquad (212.3)
$$

Keep $0<x\le 1/16$ and $0<e<1$. The radial mark $\chi$ runs from $0$ to $2\pi$. The outward crossing of $p$ occurs at $\pi/2$ and the inward crossing at $3\pi/2$. Equal increments of $\chi$ can occupy different times and angles.

Write $P(q)=q-q^3$ and $S(q)=\sqrt{1-6x-2xq}$. On the sampled shells $q=p/R-1$. For $|\lambda|\le1$, (210.15) and (210.34) give

$$
C_\lambda=1+\lambda x P(q)S(q),\qquad
D_\lambda=\frac{d\phi}{d\chi}=\frac{1}{S(q)}+\lambda xP(q).
\qquad (212.4)
$$

Here $\lambda$ labels competing profiles. I keep $p$ fixed throughout the comparison.

**Proposition 212.1 (The distinction lost at the turns).** Let $\Phi_\lambda$ be the angle swept from perihelion. The difference $\Phi_\lambda-\Phi_0$ vanishes at both turns. At the outward and inward crossings its values are $\lambda g$ and $-\lambda g$, respectively, where

$$
g=xe\left(1-\frac{2e^2}{3}\right)>0 .
\qquad (212.5)
$$

**Proof.** Integrating the second term of (212.4) gives $\lambda x[e(1-e^2)\sin\chi+e^3\sin^3\chi/3]$. Substitute the four marks. For nonzero $\lambda$ the derivative changes sign at the two crossings. $\square$

At the outward crossing itself every profile has $C_\lambda=1$. Even the local angular rate per radial mark agrees. **The difference belongs to the passage already occupied.**

## 212.4. What can a clock retain after the angle has closed?

Give the near half of a comparison two occurrences and the far half two. Add one to the near count and take one from the far count. I still have four occurrences. Now let one near occurrence occupy two clock marks and one far occurrence occupy three. The original four occupy ten marks. The replacement occupies nine.

**Theorem 212.2 (Paired counts).** In pair $i$ let the two counts change by $k_i$ and $-k_i$, with both resulting counts nonnegative. Let one occurrence in the respective classes occupy $a_i$ and $b_i$ marks. If $L$ counts occurrences and $M$ counts occupied marks, then

$$
\Delta L=0,\qquad \Delta M=\sum_i k_i(a_i-b_i).
\qquad (212.6)
$$

If every $k_i\ge0$ and every $a_i\le b_i$, the mark count decreases strictly exactly when some $k_i>0$ goes with $a_i<b_i$.

**Proof.** Each pair contributes $k_i-k_i$ to the first difference and $k_i a_i-k_i b_i$ to the second. All terms of the second sum are nonpositive under the stated order. $\square$

The clock supplies the second count in the orbital comparison. Use $t_\infty$ for its time. With $\sigma=c\tau$, the two constants of (210.12) are $\epsilon=N^2c\,dt_\infty/d\sigma$ and $J=R^2d\phi/d\sigma>0$. Set

$$
L_*=\sqrt{p^3/\mu_G},\qquad d=\sqrt{(1-2x)^2-4e^2x^2}.
\qquad (212.7)
$$

**Theorem 212.3 (Time per angle).** At fixed turning radii every member of the family has the same time per unit angle at a given radial mark,

$$
w(q)=\frac{dt_\infty}{d\phi}
=\frac{L_*d}{(1+q)^2[1-2x(1+q)]},\qquad
\frac{dt_\infty}{d\chi}=w(q)D_\lambda .
\qquad (212.8)
$$

**Proof.** At each turn $\epsilon^2=N^2(1+J^2/R^2)$. Subtract the two equations. With $B_*=1-(3+e^2)x$ this gives $J^2=p^2x/B_*$ and substitution gives $\epsilon^2=d^2/B_*$. Divide the two conserved rates to obtain $\epsilon R^2/(cJN^2)$ and use (212.3). $\square$

The derivative of $y^2(1-2xy)$ is $2y(1-3xy)>0$ for $y=1+q$ in this band. Thus $w(q)<w(-q)$ whenever $q>0$. An angle on the nearer shell occupies fewer marks of the common clock.

## 212.5. Does a positive change make Mercury early or late?

Let $u_\lambda$ be the elapsed time from perihelion to the outward mark and $T_\lambda$ the full radial period. Keep the two turns fixed. Define

$$
\begin{aligned}
A &= x\int_0^{\pi/2} P(q)w(q)\,d\chi,\\
B &= 2x\int_0^{\pi/2}P(q)[w(q)-w(-q)]\,d\chi .
\end{aligned}
\qquad (212.9)
$$

**Theorem 212.4 (Opposite changes in the two returns).** In the ideal spherical family the following relations are exact.

$$
u_\lambda=u_0+\lambda A,\quad A>0,\qquad
T_\lambda=T_0+\lambda B,\quad B<0 .
\qquad (212.10)
$$

**Proof.** The change in (212.8) per unit $\lambda$ is $x P(q) w(q)$. On the first quarter $0<q<1$ in the interior. This gives the positive integral $A$. For the full return reflect the inward half onto the outward half. Pair $\chi$ with $\pi-\chi$ there. Oddness of $P$ gives $B$. The clock order of Theorem 212.3 makes its integrand strictly negative in the interior. $\square$

For positive $\lambda$ Mercury reaches the outward mark later and completes the radial cycle sooner. The angular cancellation survives the whole return. The elapsed time retains the unequal occupation of the two halves.

## 212.6. Can I dispense with the time of perihelion?

Write $t_{\rm out},t_{\rm in}$ for the two crossing epochs in the same cycle. Put $F_0=u_0/T_0$.

**Theorem 212.5 (Two crossings and one period).** The following comparison removes the perihelion epoch and determines $\lambda$ within the fixed family.

$$
\mathcal D_\lambda=(t_{\rm in}-t_{\rm out})-(1-2F_0)T_\lambda
=2\lambda(F_0 B-A).
\qquad (212.11)
$$

**Proof.** Reflection $\chi\mapsto2\pi-\chi$ preserves $q$ and the rate in (212.8). The last quarter takes the same time as the first. The interval between the marks is $T_\lambda-2u_\lambda$. Substitute (212.10) and cancel $F_0T_0=u_0$. Since $F_0>0$ and $B<0<A$, division by the coefficient is permitted. $\square$

The epoch has dropped out. The turning radii, central calibration and common clock remain in the comparison.

## 212.7. Where did the 295 metres go?

Use the [nominal elements](https://ssd.jpl.nasa.gov/planets/approx_pos.html) and [central calibration](https://ssd.jpl.nasa.gov/astro_par.html) of (210.29). Take $a=0.38709927$ au, $e=0.20563593$, $p=a(1-e^2)$, one au $=149597870700$ m, $c=299792458$ m/s and $\mu_G=1.32712440041279419\times10^{20}$ m$^3$/s$^2$. The entries below are rounded.

| Comparison | Reciprocal value | Change per unit $\lambda$ |
|:---|---:|---:|
| Outward angle relative to reciprocity | $0$ | $+1.09747$ mas |
| Elapsed time to the outward mark | $1\,406\,167.420$ s | $+4.49864$ ms |
| Radial period | $7\,600\,562.438$ s | $-8.28384$ ms |
| Two-crossing comparison $\mathcal D_\lambda$ | $0$ | $-12.06244$ ms |

Here $F_0\simeq0.185008337364124$. The angle in milliarcseconds gives $pg\simeq295.09$ m per unit $\lambda$ along the shell. The last row predicts an orbital interval.

**Theorem 212.6 (Same shell and same time).** Start the ideal orbits at a common perihelion epoch and direction. Compare them at the time $u_0$ when the reciprocal orbit first reaches $p$. Write $w_c=w(0)$ and $D_c=D_0(\pi/2)$. At $\lambda=0$ the first variations at this fixed time are

$$
p\,\partial_\lambda\phi=p\left(g-\frac{A}{w_c}\right),\qquad
\partial_\lambda R=-\frac{peA}{w_cD_c},\qquad
0<g-\frac{A}{w_c}<g .
\qquad (212.12)
$$

**Proof.** At fixed $\chi=\pi/2$, elapsed time changes at rate $A$. Its derivative in $\chi$ is $w_cD_c>0$. Holding time fixed therefore gives $\partial_\lambda\chi=-A/(w_cD_c)$. Apply the chain rule to the swept angle and to $R$, whose derivative in $\chi$ at the crossing is $pe$. On the first quarter $w(q)<w_c$ except at the endpoint. Replacing $w(q)$ by $w_c$ in $A$ strictly increases the integral to $w_c g$. $\square$

For unit change in $\lambda$ the first variations are **$+75.03$ m tangentially and $-45.25$ m radially**. The answer has changed before I place an observer on Earth.

At any mark $\chi$ put $U(\chi)=x\int_0^\chi P(q)w(q)\,d\chi'$ with $q=e\cos\chi'$. The chain rule subtracts $U(\chi)/w(e\cos\chi)$ from the angular variation at fixed mark. At the reciprocal aphelion time the result is $-B/[2w(-e)]\simeq+0.47550$ milliarcseconds. At their respective aphelia the directions agree.

## 212.8. What did the station measure?

I used the [JPL MESSENGER range observations](https://ssd.jpl.nasa.gov/dat/planets/messenger.txt) described by [Park et al. (2017), *The Astronomical Journal* 153, 121](https://doi.org/10.3847/1538-3881/aa5be2). The table gives 813 round-trip delays from 13 stations between April 4, 2011, and March 18, 2015. The reduction uses a Doppler estimate of the spacecraft orbit to refer each delay to Mercury’s center. It includes station, transponder, atmospheric and solar plasma corrections.

I used [DE421](https://ipnpr.jpl.nasa.gov/progress_report/42-178/178C.html), published before this observing interval, and the [JPL station coordinates](https://ssd.jpl.nasa.gov/dat/planets/stations_19jul2013.txt). I transformed the rotating station positions to a common barycentric reference, allowed for approximate solid Earth tides and solved for the Mercury epoch on the return leg. For the two legs together the range residual in metres is

$$
r=\frac{c}{2}(\tau_{\rm observed}-\tau_{\rm calculated}).
\qquad (212.13)
$$

I subtracted 77 microseconds from the reception tags at stations 24, 25 and 26, leaving the measured delays unchanged. I compared both delays on a common barycentric time scale. A positive residual means the observed round trip took longer.

For the primary comparison I varied the solar radial calibration in Mercury’s motion. In a second comparison I extended the same function of $R$, with the **same Mercury value of $p$**, to the Earth–Moon barycenter and both radio legs. This extension is a separate physical choice.

Put $z=p/R-1$ and $h=x(z-z^3)$. To leading order in $x$ the fractional change in $H$ is $\lambda h$. With $v_R$ and $v_t$ the radial and transverse speeds, the leading change in radial acceleration at a fixed state is

$$
\partial_\lambda a_R=-2h\left(\frac{v_t^2}{R}-\frac{\mu_G}{R^2}\right)-h'v_R^2,
\qquad h'=-\frac{m}{R^2}(1-3z^2).
\qquad (212.14)
$$

Indeed the radial kinetic term per unit mass changes by $\lambda h\dot R^2$. Its radial equation adds $2\lambda h\ddot R+\lambda h'\dot R^2$ on the left. Insert the leading unperturbed $\ddot R$ and move these terms to the right. I integrated this forcing with solar and planetary gravity gradients along the reference trajectories.

The direct change in path length for each leg with unit tangent $\mathbf n$ is $\int h(\mathbf n\cdot\widehat{\mathbf R})^2\,d\ell$ per unit $\lambda$. It follows by varying the radial part of the spatial line element at fixed endpoints. The joint calculation also allows the endpoints and reflection time to change. All sampled rays remain above $0.792p$, within the domain of (210.34).

These are first-order changes about a numerical ephemeris. I retained the relative Earth–Moon ephemeris and the trajectories of the other planets. The shared calculation tests the specified extension of the solar profile.

## 212.9. What survives fitting the orbit?

A change in the starting orbit can reproduce part of the effect I am looking for. Give each calibration the same opportunity to change the starting orbit. Which distinction is left?

At the Mercury epoch I used the Sun-relative ephemeris distance as a proxy for the areal radius. I selected outward motion and $80^\circ<\chi<100^\circ$ by (212.3) with the nominal $p,e$. The resulting 28 observations form the set $V$. The other 785 form $U$. These sets are fixed across the three trials. Four of the withheld readings lie within one degree of the mark. The full record was available in developing this retrospective test.

Let $r$ be the unadjusted vector in (212.13), $s$ the change in calculated range per unit $\lambda$ and $X$ the columns giving the changes in range per fitted correction. In the primary fit I used six Mercury state components, three Earth–Moon barycenter components with orientation fixed and thirteen constant station offsets. The 22 columns on $U$ were linearly independent.

**Theorem 212.7 (A distinction after adjustment).** Let $X_U$ have full column rank. Set $L=(X_U^\top X_U)^{-1}X_U^\top$. Fit each $\lambda$ by equal-weight least squares on $U$. Then the residual vector on $V$ is

$$
\begin{aligned}
y_\lambda&=y-\lambda d_V,\\
y&=r_V-X_V Lr_U,\qquad d_V=s_V-X_V Ls_U.
\end{aligned}
\qquad (212.15)
$$

Two distinct parameters predict different vectors on $V$ exactly when $d_V\ne0$. For example, if a change in starting conditions reproduces the profile response on all rows, $s=Xv$ for some $v$ and $d_V=0$.

**Proof.** The fitted correction is $L(r_U-\lambda s_U)$. Subtract its effect on $V$ and subtract $\lambda s_V$. Collect terms. The difference of two resulting vectors is $(\mu-\lambda)d_V$. $\square$

For vectors on $V$ write $\langle a,b\rangle_V=|V|^{-1}\sum_{i\in V}a_i b_i$ and $\|a\|_V=\sqrt{\langle a,a\rangle_V}$. Thus $G=\|d_V\|_V$ is a root-mean-square separation in metres per unit $\lambda$.

**Corollary 212.7.1 (Finite resolution).** Closed error balls of radius $\delta$ around two predictions are disjoint exactly when $|\lambda-\mu|G>2\delta$.

**Proof.** A common point limits the separation to $2\delta$ by the triangle inequality. At any separation at most $2\delta$ the midpoint belongs to both balls. $\square$

This is (210.49) in the record the station can supply. The observed residual gives a score. Using it as a guaranteed error bound would require a further premise.

## 212.10. Which of the three readings survived?

Here are the root-mean-square residuals on the 28 withheld observations in metres of one-way equivalent range. For each of the three profiles I fitted the orbit and station offsets again on the other 785 observations. The last column gives the separation $G$ of (212.15) for a unit change.

| Where I varied the calibration | $\lambda=0$ | $\lambda=+1$ | $\lambda=-1$ | $G$ |
|:---|---:|---:|---:|---:|
| Mercury’s motion | 0.80 | 12.69 | 13.36 | 13.00 |
| Both orbits and both radio legs | 0.80 | 93.91 | 94.78 | 94.34 |

The second reading includes a change in the ruler used to make the comparison. Both rows use the same signals. They test two ways the profile enters the calculation.

Keep the first row and restore the passage to which each reading belongs. Let $E_j(\lambda)$ denote the root-mean-square residual on passage $j$. The final column gives the value $b_j$ minimizing that passage’s squared error along the fitted line. I derive it in §212.11.

| Outward passage | Readings | $E_j(0)$ | $E_j(+1)$ | $E_j(-1)$ | $b_j$ |
|:---|---:|---:|---:|---:|---:|
| December 2011 | 5 | 1.19 | 3.87 | 5.15 | $+0.1490$ |
| March 2012 | 8 | 0.34 | 6.03 | 5.72 | $-0.0263$ |
| December 2012 | 1 | 1.49 | 4.75 | 7.72 | $+0.2386$ |
| March 2013 | 4 | 0.38 | 14.80 | 14.17 | $-0.0220$ |
| June 2013 | 1 | 0.89 | 12.46 | 10.69 | $-0.0765$ |
| February 2014 | 4 | 0.93 | 17.93 | 19.78 | $+0.0489$ |
| February 2015 | 5 | 0.77 | 18.98 | 20.32 | $+0.0342$ |

**Reciprocity gave the smallest residual of the three on every passage.** It also gave the smallest absolute residual on 24 of the 28 individual readings. On December 21, 2011, for example, the residuals for $0$ and $+1$ were $+1.16$ and $-0.64$ m. The individual reading favored $+1$. The five readings taken together favored zero.

Return to station 55. Its signal of March 18, 2012, came closest to the chosen mark. At the Mercury epoch the nominal radial phase was $90.037^\circ$. The signed residuals were $+0.14$ m for zero, $+4.65$ m for $+1$ and $-4.36$ m for $-1$.

The station supplied one elapsed time. Its residual required the other observations that fixed the orbit. Even the reading closest to the crossing belongs to a larger comparison.

## 212.11. Can I improve on the winner?

In (212.15) restrict $y,d_V$ to passage $j$ and write the restrictions as $y_j,d_j$. Use the mean inner product on each group. For $G_j=\|d_j\|_j>0$ put

$$
b_j=\frac{\langle y_j,d_j\rangle_j}{G_j^2}.
\qquad (212.16)
$$

**Theorem 212.8 (The count with and without passage identity).** Assign a parameter $\lambda_i$ to each label $i$ in a finite list. Repeats are allowed. Write $a$ for the reference parameter. The number of labels that do at least as well as the reference on every passage is

$$
M_{\rm each}(a)=\left|\left\{i:\lambda_i\in\bigcap_j I_j(a)\right\}\right|,
\quad I_j(a)=[b_j-|b_j-a|,\, b_j+|b_j-a|].
\qquad (212.17)
$$

For a pooled score replace the intersection by a single interval with center

$$
b=\frac{\sum_j n_j G_j^2 b_j}{\sum_j n_j G_j^2}
\qquad (212.18)
$$

with radius $|b-a|$. Here $n_j$ counts readings on passage $j$. A group with $G_j=0$ imposes no restriction and can be dropped. Assume at least one group remains.

**Proof.** Expand the square and complete it.

$$
E_j(\lambda)^2-E_j(a)^2
=G_j^2\big[(\lambda-b_j)^2-(a-b_j)^2\big].
\qquad (212.19)
$$

The right side is nonpositive precisely on $I_j(a)$. Requiring all comparisons gives the intersection. For the pooled reading multiply each difference by $n_j$, sum and divide by the total count. Completing the square gives (212.18). $\square$

**Corollary 212.8.1 (What a single surviving value means).** For any $a$ between the least and greatest $b_j$, the intersection in (212.17) is $\{a\}$.

**Proof.** A center at or below $a$ puts the interval’s upper endpoint at $a$. A center at or above $a$ puts its lower endpoint there. All intervals contain $a$. $\square$

Take $a=0$. The first two passages already have opposite signs of $b_j$. Every nonzero change worsens at least one passage. Pool the readings and $b\simeq0.0260362$. The whole interval $[0,2b]$ now matches or improves on the reciprocal score. For the three labels $-1,0,+1$ both counts are one. Add the label $+0.02$ and the counts become **one and two**.

## 212.12. How much depends on the comparison?

The value $+0.02$ lowers the pooled error from $0.802$ to $0.731$ m. December 2011 improves from $1.191$ to $1.145$ m. March 2012 worsens from $0.341$ to $0.408$ m. This answers the opening question. I allowed another calibration and let smaller errors on one passage offset larger errors on another.

I used the withheld readings to illustrate (212.17)–(212.19). Their minimizing values are descriptions of the scores. To test a small change estimated independently of those scores, I fitted $\lambda$ on the 785 retained observations alone.

The primary fit gave $+0.00879$. With this value the withheld error fell from $0.802$ to $0.760$ m. Allow the solar gravitational parameter and quadrupole to vary and the fitted change becomes $-0.01008$. The corresponding errors are $0.53023$ and $0.53031$ m. Even the sign depends on which changes the fit admits.

I repeated the comparison of the three specified profiles with Mercury’s motion varied. Entries are again root-mean-square metres.

| Change from the primary comparison | Readings | $0$ | $+1$ | $-1$ |
|:---|---:|---:|---:|---:|
| Outward window of $\pm5^\circ$ | 13 | 0.73 | 11.69 | 12.39 |
| Outward window of $\pm15^\circ$ | 44 | 0.80 | 13.86 | 14.65 |
| Inward window of $\pm10^\circ$ | 32 | 0.95 | 9.66 | 9.82 |
| Omit $\pm30^\circ$ from fit, score $\pm10^\circ$ | 28 | 1.00 | 18.49 | 19.69 |
| Fit all six Earth–Moon state components | 28 | 0.70 | 12.68 | 13.23 |
| Fit solar $\mu_G$ and quadrupole | 28 | 0.53 | 9.76 | 9.67 |
| Also fit Earth and radio responses separately | 28 | 0.67 | 7.87 | 7.58 |
| Use DE440 | 28 | 0.75 | 12.76 | 13.28 |

[DE440](https://ssd.jpl.nasa.gov/doc/Park.2021.AJ.DE440.pdf) incorporates MESSENGER tracking. That repetition checks sensitivity to the reference ephemeris. Within a tracking pass, observations share calibration errors. Two of the seven passages contain one observation each. All seven share the orbit fitted on $U$.

These comparisons establish a ranking in the specified linearized models. A calibrated uncertainty on a small change in $\lambda$ calls for a joint fit to the underlying spacecraft tracking, planetary motion and radio propagation with their error correlations. Maximizing the swept-angle difference at fixed radius in 210 did not establish where a terrestrial range measurement is most sensitive.

## 212.13. What did the return carry?

Had I kept only the directions at successive perihelia, every profile in (212.4) would still be available to me. Keep the time occupied by the same return and the cancellation already fails. Equal increments of angle on opposite parts of the orbit occupy unequal numbers of clock marks.

At the crossing I can choose to compare the same shell or the same instant. The first comparison gives 295 metres along the shell per unit change. At the same instant the tangential change is 75 metres to first order. The station adds its own motion, its direction from Mercury and the two legs of a radio signal. Once the orbit is fitted, the 28 readings retain a separation of 13 metres per unit change in the Mercury comparison.

**Which calibration did Mercury select?** Among the three tested, the record favors the reciprocal reading $NH=1$. Under the identification of (212.2), that is the reading of a common compatible completion fraction across shells. The data distinguish it from the two specified changes in that fraction.

Theorem 212.8 gives a reason to resist one further inference. Every value between the least and greatest passage centers can be made the sole survivor by requiring that every passage do at least as well as it did at that value. Had I started with $+0.02$, that rule would have returned $+0.02$ to me. The rule alone cannot select the reference.

The existing radio record retains this distinction after the orbit is fitted. The smaller departures remain unresolved.

**The enclosing comparison defines which alternatives can be distinguished. The occupied record tells us which of those alternatives fit Mercury.**

### Numerical record

The companion archive contains the JPL numerical rows, code, residuals and passage scores. Independent least-squares solutions agree on the DE421 residuals. Direct integration and closed forms agree on the orbital timing shifts. I calculated the profile comparisons in §§212.10–12 from the reduced observations for this addendum.

### Formal verification

The [Lean proofs](https://github.com/r2dscience/r2d-lean/tree/main/Addendum212) cover the paired counts, the angular and clock comparisons at fixed turns, the first variations along a continuous local crossing branch, least-squares adjustment, finite resolution and both ways of counting admissible profiles. The [rounding proof](https://github.com/r2dscience/r2d-lean/blob/main/Addendum212/R2D212/Rounding.lean) obtains the counts in §212.11 from bounds on the reported scores. The [numerical companion](https://github.com/r2dscience/r2d-lean/tree/main/Addendum212/numerics) supplies the range calculation and the checks on the observational tables. The physical calibration, the orbital model and the tracking data are inputs.
