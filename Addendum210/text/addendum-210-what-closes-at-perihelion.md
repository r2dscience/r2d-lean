---
r2d_id: "addendum-210"
title: "R²D Addendum 210 — What Closes at Perihelion?"
subtitle: "Mercury’s perihelion advance and the count across two shells"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 210
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-25"
promotion_basis: "explicit_author_authorization_2026-12-25"
date: "2026-12-25"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 25, 2026  
**Status:** Author-approved for canon publication

**I gave you the time of every closest approach. I gave you the direction of the first one and the number of returns it took to reach that direction again. You still could not tell me where to look for the second. What did I leave out?**

## 210.1. Where do I look next?

Give me a clock with four places. Let the first place mark closest approach. Each time I reach that place again I carry one completed radial cycle into a second count.

Give the second count twelve distinguishable directions. Begin at zero. Each time the first clock returns, move the direction by one place. Now repeat the comparison moving it by seven places. Try once more moving it back one place. Read all directions modulo twelve.

| Places moved per return | Start | First return | Fourth return | First joint return |
|:---|---:|---:|---:|---:|
| $1$ | 0 | 1 | 4 | 48 steps |
| $7$ | 0 | 7 | 4 | 48 steps |
| $-1$ | 0 | 11 | 8 | 48 steps |

Every direction clock visits all twelve places. Every one closes after forty-eight steps. In the first two comparisons I can even give you the same direction at the fourth return. At the first return the two readings point opposite ways.

Mercury gives us the question in a form Kepler would have recognized. The planet reaches its least separation from the Sun again. **Has the line from the Sun to that occurrence returned?**

The leading spherical relativistic contribution to the change in direction is about a tenth of an arcsecond per radial return. I want to know which enclosing comparison supplies that small remainder.

## 210.2. How many turns did I count?

Read the two clocks against one reference. Let $L,K$ be positive integers. Let $h$ be the number of direction marks carried by each radial return. Represent it by any nonnegative residue. At step $t$ my record is

$$
\left(t\bmod L,\quad h\lfloor t/L\rfloor\bmod K\right).
\qquad (210.1)
$$

**Theorem 210.1 (The two periods).** The first positive joint return takes $LK/\gcd(K,h)$ steps. If I keep only the endpoints of $n$ radial cycles, each attainable difference admits exactly $\gcd(K,n)$ shifts among the $K$ choices.

**Proof.** A return of the first entry requires $t=Ln$. The second returns when $K$ divides $nh$. Cancel $\gcd(K,h)$. The least positive $n$ left is $K/\gcd(K,h)$, including $n=1$ for $h=0$.

Now keep $n$ fixed. Two shifts $h,k$ give the same endpoint exactly when $K$ divides $n(h-k)$. Divide by $g=\gcd(K,n)$. The remaining factor of $n$ is coprime to $K/g$. Thus $h$ and $k$ have the same remainder modulo $K/g$. There are $g$ such choices. $\square$

On the twelve-place clock a difference of four after four returns admits $1,4,7,10$. Keeping the full period eliminates $4$ and $10$. It still leaves $1$ and $7$.

**What did the reference do?** If it advanced by $k$ places at each return, I read $h-k$. I must say which enclosing comparison kept the direction against which I measured the turn.

Let $\phi$ now count the accumulated azimuth in radians in that reference, increasing with the motion. For one passage between successive minima write

$$
\delta=\Delta\varpi=\Delta\phi-2\pi,\qquad
\eta=\frac{\delta}{2\pi}.
\qquad (210.2)
$$

For the Sun and Mercury I will use a fixed direction in the orbital plane in the static spherical comparison. The endpoint retains $\delta$ modulo $2\pi$. The accumulated comparison retains whole turns as well. I will use the latter throughout. The excess $\eta$ counts turns per radial return.

## 210.3. Did the Hopf marks supply the advance?

In [Addendum 209, §§10–12](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md) I represented a completed orbital comparison at fixed size by two marks $A,B$ with $|A|^2+|B|^2=1$. The directed reading and the sense of circulation were carried by

$$
Z=-2A\overline B=e\,\exp(i\varpi),\qquad
j=|A|^2-|B|^2,\qquad |Z|^2+j^2=1.
\qquad (210.3)
$$

Here $e$ denotes eccentricity. At $e=0$ there is no direction to perihelion. Take $0<e<1$ and choose the positive sense.

**Theorem 210.2 (The directed return).** For unit complex numbers $s,w$,

$$
(A,B)\longmapsto(swA,s\overline w B)
\quad\Longrightarrow\quad
(Z,j)\longmapsto(w^2 Z,j).
\qquad (210.4)
$$

If $Z_{n+1}=uZ_n$ and $Z_0\ne0$, the direction returns after $n$ cycles exactly when $u^n=1$. If the reference rotates by $v$ each cycle, the relative multiplier is $u\overline v$.

**Proof.** The mixed product contains $s\overline s=1$ and two copies of $w$. Both squared magnitudes stay fixed. Induction gives $Z_n=u^nZ_0$. Cancel $Z_0$. Comparing with a reference $V$ uses $Z\overline V$, which acquires the multiplier $u\overline v$. $\square$

One ordinary orbit in 209 gives $s=-1,w=1$. Both fine marks reverse. The contribution to the directed advance is zero. To read a change $\delta$, put $w=\exp(i\delta/2)$. The comparison now expresses the advance exactly. It accepts **every** value of $\delta$.

The completed radial cycle is the One in the first count. It enters the next count as one occurrence bearing a direction. Its two turning distances and its first direction label the cycle. I have made no assumption that every intervening position lies on a closed ellipse.

**Which comparison fixes the relative turn?** For that I have to return to the count covered up in Addendum 208.

## 210.4. Can I keep every visible record and change the count?

Give two shells four labels each. Keep also a reference mark on each shell. Write $w_i$ for the visible label and $z_i$ for the reference. The enclosure specifies which differences $w_i-z_i$ it admits, modulo four. In catalog $A$ admit two differences at each shell. In $B$ admit one at the first and all four at the second.

| Catalog | Admitted differences | References per visible pair | Complete records |
|:---|:---|---:|---:|
| $A$ | $\{0,1\},\ \{0,1\}$ | $2\cdot2=4$ | 64 |
| $B$ | $\{0\},\ \{0,1,2,3\}$ | $1\cdot4=4$ | 64 |

Each of the sixteen visible pairs occurs four times in each catalog. Cover just the first label and retain the references and the second label. I can put back two labels in $A$ and only one in $B$. Cover the second instead. I can put back two in $A$ and four in $B$.

**Theorem 210.3 (Simultaneous realization).** Give a finite set of shells $n_i$ cyclic labels each. Choose any integers $1\le d_i\le n_i$. A single joint domain realizes all the fractions $f_i=d_i/n_i$ with the same normalized distribution of visible records for every such choice.

**Proof.** Choose $S_i$ of size $d_i$ on the $i$th clock. Admit precisely the pairs of records with $w_i-z_i\in S_i$ at every shell. For fixed $w$ choose one difference at each shell. Subtraction determines $z$ uniquely. Thus

$$
W(w)=\prod_i d_i,\qquad
\Theta=\left(\prod_i n_i\right)\left(\prod_i d_i\right).
\qquad (210.5)
$$

Each $w$ has the same fraction $1/\prod_i n_i$ of the complete count. With $z$ and all other entries retained the answers at $i$ are exactly $z_i+S_i$. There are $d_i$ of them. $\square$

The retained references belong to the enclosure in this construction. The available labels on the first shell have the same multiplicity in both catalogs. In one, the retained surroundings admit half of them. In the other, they admit a quarter. The example establishes freedom at any finite list of cuts. Matching the same physical clock and ruler across those cuts is the next question.

## 210.5. Which gravitational reading does Kepler fix?

Begin with the enclosing area $\mathcal A$. Use the background ruler to express its areal radius $R$. Let $N$ be the rate of a supported clock relative to a common clock at infinity. Write $d\ell=H\,dR$ for a proper radial interval. In the static spherical representation of [Addenda 41](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-041-gravitational-area-occurs-before-areal-radius.md) and [158, §9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.md),

$$
R=\sqrt{\mathcal A/(4\pi)},\qquad
ds^2=-N^2c^2dt_\infty^2+H^2dR^2+R^2d\Omega_2^2.
\qquad (210.6)
$$

The angular coordinates describe the directions on a physical shell. The sphere in (210.3) labels whole orbital closures at one size. A turn on one sphere acquires a reading on the other only through an assigned comparison.

Use a connected exterior $R>R_0\ge0$ with $N,H>0$, differentiable coefficients and $N,H\to1$ at infinity. Take freely orbiting test motion to be geodesic. Let $\mu_G=GM$ be the calibrated central parameter and $m=\mu_G/c^2$ its length reading.

**Theorem 210.4 (The circular clock).** On an exterior admitting timelike circular geodesics throughout, the following two conditions are equivalent.

$$
\Omega^2=\frac{c^2}{2R}(N^2)'=\frac{\mu_G}{R^3}
\quad\Longleftrightarrow\quad N^2=1-\frac{2m}{R}.
\qquad (210.7)
$$

**Proof.** On an equatorial circle the radial geodesic equation equates $c^2NN'(dt_\infty/d\tau)^2$ with $R(d\phi/d\tau)^2$. The common inverse radial coefficient cancels. Divide by the square of the common clock rate. The prime indicates differentiation in $R$.

The circular law now gives $R^2NN'=m$. The derivative of $N^2+2m/R$ vanishes. Connectedness gives a single constant. Normalization at infinity sets it to one. Differentiate to recover the converse. $\square$

In [Addendum 40](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-040-keplerian-closure-occurs-before-gravitational-force.md) the recurrence compares a whole period with the size of the occupied closure. Extending the circular law exactly across the exterior is a physical condition. I will test the weaker leading law separately. For now I can insert $H=1$ or $H=1/N$ and read exactly the same circular period on every admissible shell. Mercury’s eccentric return compares different shells.

## 210.6. Which count goes with a proper radial step?

Cover the label at shell $i$. Let $W_i$ count the different surroundings left in view. The enclosing count $\Theta$ of full records gives $K_i^{\rm cut}=\Theta/W_i$ completions per retained record. With $n_i$ available labels let $f_i=K_i^{\rm cut}/n_i$. From [Addendum 208, §§9 and 15–16](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md),

$$
\Delta U_i=\frac{W_i}{\sum_jW_j},\qquad
f_i n_i\Delta U_i=\frac{\Theta}{\sum_jW_j}.
\qquad (210.8)
$$

Give each available label a common area unit, use equal proper steps and let the supported clock have a common increment per unit of $U$. Replacing $n_i$ by area in its common unit and $\Delta U_i$ by the corresponding clock increment in (210.8) gives a constant product $f_i\mathcal A_i\Delta N_i/\Delta\ell_i$. In a smooth refinement with convergent difference quotients this gives constant $f\mathcal A\,dN/d\ell$. Let $f_\infty>0$ be the far limit.

Measure the specific work of a slow lift in the common clock unit, $c^2dN$, per proper step. Compare that measurement with the circular reading. Put $t=m/R$ and $s=R^2/\ell_B^2$, where $\ell_B$ is the background ruler.

$$
g_\infty=c^2\frac{dN}{d\ell},\quad
Q=\frac{R^2g_\infty}{\mu_G},\quad
C(t)=\frac{f(s)}{f_\infty}.
\qquad (210.9)
$$

**Theorem 210.5 (The radial calibration).** In the exact circular class,

$$
Q=\frac1{NH},\qquad
\left[\,fQ=f_\infty\ \Longleftrightarrow\ NH=C(t)\,\right].
\qquad (210.10)
$$

**Proof.** Substitute $dN/d\ell=N'/H$ and $R^2NN'=m$. The calibrated product is $fQ$ in common units. At infinity it equals $f_\infty$. Multiplication by $NH$ gives the equivalence. $\square$

This gives the support comparison of [Addendum 199, §6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-199-what-does-pi-count-in-physics.md) a specific reading. A common completion fraction gives $Q=1$ and $H=1/N$. Using $R\Omega^2$ as the support would give $Q=1$ for every $H$. That procedure would count the circular reading twice. The independent comparison is the change of a supported clock per proper radial step.

## 210.7. What do the two turning distances determine?

Let $R_p$ and $R_a$ be the minimum and maximum areal radii. Use them to define $p,e,a$. The symbols label a radial cycle even when the next minimum lies in a different direction.

$$
R_p=\frac{p}{1+e},\quad R_a=\frac{p}{1-e},\quad
a=\frac{R_p+R_a}{2},\quad p=a(1-e^2).
\qquad (210.11)
$$

Put $x=m/p$, $y=p/R$. Use $\sigma=c\tau$ along the orbit and take $\phi$ increasing. The static and rotational symmetries give the constants $\epsilon=N^2c\,dt_\infty/d\sigma$ and $J=R^2d\phi/d\sigma$. Normalizing the timelike tangent in (210.6) gives

$$
(NH)^2\left(\frac{dR}{d\sigma}\right)^2
=\epsilon^2-N^2\left(1+\frac{J^2}{R^2}\right).
\qquad (210.12)
$$

Since $dR/d\sigma=-(J/p)\,dy/d\phi$, put $k=p^2/J^2$, $A_0=(\epsilon^2-1)k$ and $B_0=xk$. Use the circular clock in (210.7).

$$
(NH)^2\left(\frac{dy}{d\phi}\right)^2
=F(y)=A_0+2B_0y-y^2+2xy^3 .
\qquad (210.13)
$$

**Theorem 210.6 (The two turns).** The zeros $1+e,1-e$ with $e>0$ determine

$$
\begin{aligned}
B_0&=1-(3+e^2)x,\\
F(y)&=[e^2-(y-1)^2]\,[1-(4+2y)x].
\end{aligned}
\qquad (210.14)
$$

**Proof.** Subtract the two zero equations and divide by $4e$. This gives $B_0$. The proposed product has the same cubic and quadratic terms as $F$. Their difference has degree at most one and vanishes at both turns. It vanishes everywhere. $\square$

The sector reading $d\mathcal A_{\rm sec}=R^2d\phi/2$ gives equal swept sectors per unit of $\sigma$, since $d\mathcal A_{\rm sec}/d\sigma=J/2$. This uses the areal radius in the orbital plane. The proper area element on a spatial slice would also contain $H$.

Neither zero used $H$. The turning distances determine the polynomial on the right. To learn how much azimuth is occupied between its zeros I still need the factor on the left.

## 210.8. How much direction goes with one radial cycle?

Put $y=1+e\cos\chi$ on one outward and one inward passage. The radial mark $\chi$ advances from zero to $2\pi$. Write $q=e\cos\chi$ and $t=x(1+q)=m/R$.

This choice labels the two turns with one clock. Equal increments of $\chi$ generally occupy unequal intervals of proper time. In particular $\chi$ differs from the eccentric anomaly used for the area samples of 209.

**Theorem 210.7 (The angular remainder).** Suppose $0<e<1$, $x>0$ and $(6+2e)x<1$. In the calibrated class of Theorem 210.5 the azimuth per radial mark and its excess over a full turn are

$$
D(\chi)=\frac{d\phi}{d\chi}
=\frac{C(x(1+q))}{\sqrt{1-(6+2q)x}},
\qquad
\eta=\frac1{2\pi}\int_0^{2\pi}[D(\chi)-1]\,d\chi .
\qquad (210.15)
$$

**Proof.** The first bracket of (210.14) is $e^2\sin^2\chi=(dy/d\chi)^2$. On each open passage cancel this factor after changing variables in (210.13). The second bracket has its minimum at perihelion. The stated inequality makes it positive. Take the positive square root, use $NH=C(t)$ and extend the resulting expression continuously to the two endpoints. Integrating gives (210.2). $\square$

**Where did the three enter?** The clock deficit $2xy$ multiplies the angular term $y^2$ in (210.12) after rescaling. This gives $2xy^3$. When $NH=1$, differentiate (210.13) on an open passage and divide by $2\,dy/d\phi$.

$$
\frac{d^2y}{d\phi^2}+y=B_0+3xy^2 .
\qquad (210.16)
$$

The very same three appears in the mean of half of $6+2q$. It can be read from the angular count without differentiating at a turn.

For $C=1$ the integral agrees with [Barack and Sago, §II, equations 1–9](https://arxiv.org/pdf/1101.3331). Their dimensionless semilatus rectum is $1/x$.

## 210.9. Which part accumulates?

Write $\langle h\rangle$ for the uniform mean in $\chi$ over one return. First let the fraction of compatible replacements stay constant across shells. Then $C=1$. Put $z=(6+2q)x$.

**Theorem 210.8 (The reciprocal advance).** For $0\le x\le1/16$ and $0\le e\le1$ in the integral, let $\eta_0$ denote the mean excess for $C=1$. Then

$$
0\le\eta_0-3x-\frac38(36+2e^2)x^2\le512x^3 .
\qquad (210.17)
$$

The endpoint values of $e$ here concern the integral as a function. A directed perihelion requires an eccentric orbit.

**Proof.** Since $0\le z\le8x\le1/2$, put $v=\sqrt{1-z}$, so $2/3\le v\le1$. Direct multiplication gives

$$
\frac1v-1-\frac z2-\frac{3z^2}{8}
=\frac{(1-v)^3(3v^2+9v+8)}{8v}.
\qquad (210.18)
$$

The right side is nonnegative. The quadratic in the numerator is at most twenty, and $8v(1+v)^3\ge20$. The remainder is therefore at most $(1-v^2)^3=z^3$.

Now $\langle q\rangle=0$ and $\langle q^2\rangle=e^2/2$. The mean of $z/2$ is $3x$. The mean of $z^2$ is $(36+2e^2)x^2$. Average the two bounds. $\square$

In radians the result reads

$$
\delta_0=6\pi x+\frac{3\pi}{2}(18+e^2)x^2+\rho,
\qquad 0\le\rho\le1024\pi x^3.
\qquad (210.19)
$$

The first-order excess at a specified mark is $(3+e\cos\chi)x$. The cosine changes the reading within each cycle and contributes zero to the accumulated first-order angle. At the next order its square survives.

**What had to be counted to retain that square?**

## 210.10. Can four marks replace the continuous reading?

Give me four marks a quarter radial turn apart. Begin anywhere. Put $u=e\cos\alpha$ and $v=e\sin\alpha$ at the first mark. The four entries of $q$ are $u,-v,-u,v$. They sum to zero and their squares sum to $2e^2$.

**Theorem 210.9 (Replacement of the angular mean).** Give a nonempty finite list of marks equal weight. Suppose $|q_i|\le1$, their mean is zero and their mean square is $e^2/2$. Let $\eta_F$ be the mean of $1/\sqrt{1-(6+2q_i)x}-1$ over the list. For $0\le x\le1/16$,

$$
|\eta_F-\eta_0|\le512x^3 .
\qquad (210.20)
$$

In particular the four marks above satisfy the bound at every starting phase.

**Proof.** The list and the continuous reading agree on every quadratic in $q$. Apply (210.18) to each entry separately. Both means lie in the same interval (210.17). Its width bounds their difference. $\square$

**Corollary 210.9.1 (Two marks).** A pair of opposite radial marks with entries $q,-q$ always retains the first coefficient. It retains the second exactly when $2q^2=e^2$.

**Proof.** The pair has mean zero and mean square $q^2$. Its quadratic coefficient is $3(36+4q^2)/8$. Compare with (210.17). $\square$

| Marked comparison | Mean of $q$ | Mean of $q^2$ |
|:---|---:|---:|
| Closest and farthest | $0$ | $e^2$ |
| Both crossings of $R=p$ | $0$ | $0$ |
| All four together | $0$ | $e^2/2$ |

In 209 a quarter turn distinguished two relative alignments. Here the four places preserve the two moments that enter the first two corrections. They answer different questions on different clocks.

I have used the constant completion fraction. **What change in the count across shells would change the leading angle itself?**

## 210.11. Which two shell counts settle the first correction?

In equation (208.20) the limiting count of compatible extensions is $E(s)=4\pi s f(s)$. First take the counting limit at each threshold. Then compare large thresholds using one physical calibration. The two shells at $s$ and $4s$ have radii $R$ and $2R$. Their compactness readings are $t=m/R$ and $t/2$.

$$
\frac{E(4s)}{4E(s)}=\frac{C(t/2)}{C(t)},\qquad
B(t)=\frac2t\left[1-\frac{E(4s)}{4E(s)}\right].
\qquad (210.21)
$$

Both the area coefficient and the absolute completion fraction at infinity have canceled. Dividing by $t$ keeps a difference I would lose in the ratio alone.

**Theorem 210.10 (The two-shell test).** For $C(t)\to1$ as $t\downarrow0$ and any finite $\beta$,

$$
B(t)\longrightarrow\beta
\quad\Longleftrightarrow\quad
\frac{C(t)-1}{t}\longrightarrow\beta .
\qquad (210.22)
$$

**Proof.** Write $b(t)=(C(t)-1)/t$. Then $C(t)B(t)=2b(t)-b(t/2)$. This proves the implication from right to left.

Conversely take $g(t)=C(t)-1-\beta t$. If $|C(u)B(u)-\beta|\le\varepsilon$ for $0<u\le t$, then

$$
|g(u)-g(u/2)|\le\varepsilon u/2,\qquad
|g(t)-g(t/2^n)|\le\varepsilon t(1-2^{-n}).
\qquad (210.23)
$$

Let $n$ increase. Since $g(t/2^n)\to0$, division by $t$ gives $|b(t)-\beta|\le\varepsilon$. The product $CB$ tends to $\beta$, so this bound holds at every sufficiently small positive $t$. $\square$

This is the radius-doubling form of Theorem 208.10. I must take the shell-count limit before I try to resolve the small difference in (210.21). Rounding either count first can obscure that difference. Doubling $R$ multiplies available shell area by four. The departure of the **completion count** from that factor is the quantity we have to resolve.

## 210.12. Can I read the angle from the count before I fit an orbit?

Keep the physical comparisons in §§210.5–8. Fix the central calibration and the eccentricity. Increase $p$ so that $x=m/p$ decreases toward zero. Write $\eta_C$ for the excess in (210.15).

**Theorem 210.11 (From shell counts to perihelion).** Suppose $C$ is continuous near zero, $C(0)=1$, and the two-shell limit in (210.22) exists. Then

$$
\boxed{\displaystyle
\lim_{x\downarrow0}\frac{\delta_C}{2\pi x}
=3+\lim_{R\to\infty}\frac{2R}{m}
\left[1-\frac{E(4s)}{4E(s)}\right]=3+\beta .}
\qquad (210.24)
$$

**Proof.** By Theorem 210.10 extend $b(t)$ continuously to $b(0)=\beta$. Substitute $C(t)=1+t b(t)$ and $t=x(1+q)$ in (210.15).

$$
\frac{\eta_C-\eta_0}{x}
=\left\langle(1+q)
\frac{b(x(1+q))}{\sqrt{1-(6+2q)x}}\right\rangle .
\qquad (210.25)
$$

The arguments $x(1+q)$ and $(6+2q)x$ lie between zero and $8x$. The quotient inside the mean tends uniformly to $\beta$ by continuity at the origin. The factor $1+q$ is nonnegative and has mean one. Thus the right side tends to $\beta$. Theorem 210.8 supplies the three. $\square$

**Corollary 210.11.1.** The leading coefficient is three exactly when

$$
\frac{E(4s)}{4E(s)}=1+o(m/R).
$$

**Proof.** The stated condition is $\beta=0$. $\square$

Exact fourfold growth suffices. Even $C(t)=1-t^2$ gives the same leading coefficient while failing exact fourfold growth at every positive $t<1$. By contrast $C(t)=1-t$ gives a limiting area ratio of one yet changes the coefficient to two.

For $C(t)=1-t$, equation (210.21) gives $B(t)=-1/(1-t)$. The small excess of the outer count over four times the inner count lowers the angular coefficient by one.

**That is the precision required of the enclosing count.** A count correct through its area term can lose an entire third of the advance.

## 210.13. Can I dispense with either gravitational comparison?

**Keep the circular clock.** Choose $H=N^{-\gamma}$ for a fixed real $\gamma$. Then $NH=(1-2t)^{(1-\gamma)/2}$. Its first correction is $(\gamma-1)t$. Theorem 210.11 gives

$$
\eta=(2+\gamma)x+o(x).
\qquad (210.26)
$$

In particular $H=1$ gives $2x$ to first order. The local coefficient at any radial mark is then $(3+q)-(1+q)=2$. These radial calibrations share the exact circular clock. For $C>1$ choose $f_\infty$ small enough that $f_\infty C\le1$ on the comparison range.

**Keep the common support.** Now choose $N=1-m/R$ and $H=1$. Direct differentiation gives $R^2g_\infty=\mu_G$. The circular law reads $\Omega^2=(\mu_G/R^3)(1-m/R)$. Kepler's leading circular term survives.

**Theorem 210.12 (A second clock).** In this comparison the leading excess is $3x/2$ turns per radial return.

**Proof.** With the notation of §210.7, the right side of (210.13) becomes

$$
F_*(y)=A_0+2B_0y-(1+xB_0)y^2+2xy^3-x^2y^4 .
\qquad (210.27)
$$

Set both turning values to zero. Subtraction and division by the turning factor give

$$
\begin{aligned}
B_0&=(1-2x)[1-(1+e^2)x]/(1-x),\\
F_*(y)&=[e^2-(y-1)^2]\,G_*(y),\\
G_*(y)&=1+xB_0-(4+2y)x+(y^2+2y+3+e^2)x^2 .
\end{aligned}
\qquad (210.28)
$$

Now $G_*=1-(3+2y)x+O(x^2)$. The angular ratio is $(1-xy)/\sqrt{G_*}$. Its linear coefficient is $(3+2y)/2-y=3/2$ at every mark. The expansion is uniform on the compact turning interval for sufficiently small $x$, since $G_*=1$ at zero. Average to obtain the result. $\square$

The exact circular clock leaves the radial comparison open. The common support leaves the circular clock open. Either change alters the leading advance.

## 210.14. How much does Mercury advance?

Use the nominal elements in [JPL Table 1](https://ssd.jpl.nasa.gov/planets/approx_pos.html) at the reference epoch and the [JPL constants](https://ssd.jpl.nasa.gov/astro_par.html). For this calculation set

$$
\begin{aligned}
a&=0.38709927\ {\rm au},& e&=0.20563593,\\
1\ {\rm au}&=149597870700\ {\rm m},& c&=299792458\ {\rm m/s},\\
\mu_G&=1.32712440041279419\times10^{20}\ {\rm m^3/s^2}.
\end{aligned}
\qquad (210.29)
$$

Use these Kepler elements to label the turns by (210.11). They give $p=5.546046913\times10^{10}$ m and $x=2.662482056\times10^{-8}$. One turn has $1{,}296{,}000$ arcseconds. Use the same nominal Kepler period for every entry in this comparison.

$$
T_K=\frac{2\pi}{86400}\sqrt{\frac{a^3}{\mu_G}}
=87.96946593\ {\rm days},\qquad
S(\eta)=1296000\,\eta\,\frac{36525}{T_K}.
\qquad (210.30)
$$

Use metres for $a$ in the period formula and the numerical count of days for $T_K$ in the conversion. A Julian century has $36525$ days.

| Clock | Radial reading | Leading turns | Arcseconds per Julian century |
|:---|:---|---:|---:|
| $N=1-t$ | $H=1$ | $3x/2$ | 21.49 |
| $N^2=1-2t$ | $H=1$ | $2x$ | 28.65 |
| $N^2=1-2t$ | $H=1/N$ | $3x$ | 42.98 |
| $N^2=1-2t$ | $H=1/N^2$ | $4x$ | 57.31 |

**Theorem 210.13 (Mercury in the reciprocal comparison).** The leading angle rounds to $0.1035173023$ arcseconds per radial return. Under the nominal conversion,

$$
42.98047540973<S(3x)<42.98047540974.
\qquad (210.31)
$$

**Proof.** Substitution of (210.29) makes $p$ and $x$ rational. Multiply $3x$ by the number of arcseconds in one turn. Bound the square root in (210.30) by squaring positive rational endpoints and use the twenty-decimal bounds on $\pi$. This places $T_K$ between $87.9694659314964130$ and $87.9694659314964131$ days. Divide by the positive endpoints in reverse order. $\square$

## 210.15. What does the last decimal measure?

In the third row of the table the fraction is constant. For the second row the fraction is proportional to $N$. Hold the circular clock fixed and subtract the two leading results. The radial comparison accounts for $14.3268251$ arcseconds per nominal Julian century in that subtraction. It is the difference between two calculations with the same inputs.

**Corollary 210.13.1 (An interval for the full return).** Let $Y$ stand for the integral $\eta_0$ or the mean of the four marks of §210.10 at any starting phase. Then

$$
42.98048057139<S(Y)<42.98048057140.
\qquad (210.32)
$$

**Proof.** Insert (210.29) into the two endpoints of (210.17) and apply the increasing conversion (210.30). Theorem 210.9 puts the four-mark reading in that same interval. $\square$

The additional digits certify the evaluation of a specified integral. I kept $T_K$ fixed even for the full integral. A prediction at this accuracy for a measured century would also require the radial period in the chosen time reference, the correspondence between fitted elements and turning radii, and the other contributions to the orbit.

**What is the reported $42.98$?** In the analysis of Mercury tracking by [Genova and colleagues](https://pmc.ncbi.nlm.nih.gov/articles/PMC5773540/), other planets contribute about $531.63$ arcseconds per Julian century. The leading relativistic contribution adds about $42.98$. Solar oblateness and rotation also enter the comparison. The third row recovers the leading spherical contribution without using that number to fix a coefficient.

**Change the scale.** For the star S2, [the GRAVITY Collaboration, Table E.1](https://arxiv.org/pdf/2004.07187) gives a fitted angular semimajor axis of $125.058$ milliarcseconds, distance $8246.7$ parsecs, $e=0.884649$ and central mass $4.261\times10^6$ solar masses. The small-angle conversion gives $a=0.125058\times8246.7$ au. With the same solar mass parameter I obtain

$$
x\simeq1.87591\times10^{-4},\qquad
6\pi x\simeq12.16\ {\rm arcminutes\ per\ radial\ return}.
\qquad (210.33)
$$

The collaboration reports about twelve arcminutes. This checks the change of scale using jointly fitted quantities. The star and the planet put the same question to the count. **Can an advance identify which shell fractions produced it?**

## 210.16. What can an entire family of returns miss?

Fix $p$ and the central calibration, hence fix $0<x\le1/16$. Vary the eccentricity. The sampled band lies in $0<t<2x$. Could every eccentricity give exactly the reciprocal advance while the local radial comparison changes?

**Theorem 210.14 (Equal advances at one scale).** For $|\lambda|\le1$ put $r=t/x-1$ and choose on the band

$$
C_\lambda(t)=1+\lambda x(r-r^3)\sqrt{1-4x-2t}.
\qquad (210.34)
$$

The profiles have $C_\lambda(0)=1$, are positive, and differ from one another. For every $0<e<1$,

$$
\eta_{C_\lambda}(x,e)=\eta_0(x,e).
\qquad (210.35)
$$

**Proof.** On the closed band $|r|\le1$. Both $|r-r^3|$ and the square root are at most one. Thus $1-x\le C_\lambda\le1+x$. At either endpoint the correction vanishes. At $r=1/2$ its coefficient of $\lambda$ is positive.

Substitute $t=x(1+q)$ in (210.15). The square roots cancel. The change in the angular reading is exactly

$$
D_\lambda(\chi)-D_0(\chi)=\lambda x(q-q^3).
\qquad (210.36)
$$

At $\chi+\pi$ the value is the negative of the value at $\chi$. Every increase has an equal decrease on the opposite half of the return. The integral of the difference is zero. $\square$

Choose $f_\infty=1/2$. Then $f=f_\infty C_\lambda$ is an admissible fraction on the band. Theorem 210.3 realizes rational approximations to these values on any finite set of shells. The profiles describe different radial calibrations $H=C_\lambda/N$.

**There is a comparison that separates them on the very same orbit.** At perihelion $q=e$. The change in the limiting local ratio is $\lambda x e(1-e^2)$. At the outward crossing in §210.19 I can make the distinction with a single angle swept from perihelion.

## 210.17. Which returns recover a shell?

In the last comparison I fixed $p$ and changed eccentricity. Now let the scale vary. At each chosen $p$ take a succession of smaller positive eccentricities. Retain the radial period $T_r$ and the unwrapped azimuth in the same time reference. Write $\Omega_r=2\pi/T_r$ and $\Omega_\phi=\Delta\phi/T_r$.

**Theorem 210.15 (Recovery by small excursions).** Let $0<x<1/6$ and let $C$ be continuous on the shells in the comparison. Then

$$
K(x)=\lim_{e\downarrow0}\frac{\Omega_\phi}{\Omega_r}
=\lim_{e\downarrow0}(1+\eta_C)
=\frac{C(x)}{\sqrt{1-6x}} .
\qquad (210.37)
$$

Thus agreement of the advances for all sufficiently small positive eccentricities at this $x$ forces equality of the two profiles at $x$.

**Proof.** The two frequencies share the same period. Their ratio is $\Delta\phi/(2\pi)$. In (210.15) the variable $q$ is bounded in magnitude by $e$. As $e$ decreases to zero the numerator tends uniformly to $C(x)$ and the denominator to the positive number $\sqrt{1-6x}$. The mean has the same limit. Multiply by $\sqrt{1-6x}$ to recover $C(x)$. $\square$

At the center of the band in (210.34), $r=0$. Every profile there gives one. Thus the preceding theorem and this one agree exactly. Change $p$ and I move the center of the next comparison to a different shell.

**Corollary 210.15.1 (An independent clock test).** At the limiting shell $R=p$,

$$
Q\,K(x)\sqrt{1-6x}=1,\qquad
\frac{f(s)}{f_\infty}=K(x)\sqrt{1-6x}.
\qquad (210.38)
$$

**Proof.** Substitute (210.10) and (210.37). $\square$

Measure the supported clock gradient per proper step for $Q$. Compare it with the frequency ratio of a freely orbiting body. The first identity checks the static comparison. To check the second independently I need the completion fraction from the enclosing record. At an exactly circular orbit the perihelion direction disappears. The limit uses distinguishable radial excursions throughout.

## 210.18. What closed at perihelion?

Mercury again occupies the least areal separation admitted by the radial cycle. At that boundary one radial return is complete. The direction of the occurrence survives in a larger comparison.

In the opening example the direction advanced one place, seven places or back one place. All three clocks finished together. Knowing the count of places and the time of every return left the choice open. In 209 the common reversal of both marks gave the same directed reading. An additional turn of those marks contributes nothing to Mercury’s advance.

**Where did the observed coefficient enter?** The exact circular recurrence fixed the clock. Retaining the surroundings fixed the question I had to ask of the shell. How many replacements does that same record still admit? The comparison of two such counts leads to (210.24).

When the completion count grows fourfold on doubling the radius to the precision of Corollary 210.11.1, the leading angle reads

$$
\Delta\varpi=\frac{6\pi GM}{c^2a(1-e^2)}
+o\!\left(\frac{GM}{c^2p}\right).
\qquad (210.39)
$$

[Addendum 42, §§7–9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-042-gravitational-retention-occurs-before-schwarzschild-geometry.md) obtained reciprocity from the static spherical vacuum equations. Here the physical step is to identify the count of compatible extensions with the supported clock comparison under the calibrations of 208. Both give the reciprocal reading when the completion fraction is constant.

**Does enclosing compatibility alone require that fraction?** No. Theorem 210.3 permits different fractions with identical visible counts. Theorem 210.14 permits different calibrated fractions with identical advances at a fixed scale. Inferring the fraction from Mercury and then using it to explain Mercury would return my own reading to me.

**The radial cycle closes. Its direction enters the next count. The enclosing comparison determines how far it turns.** To predict the advance I still need an independent reading of the compatible fraction on two shells. There is another question I can answer on this orbit. Which single direction best distinguishes the calibrations that give the same advance?

## 210.19. Where would I put one more mark?

Give me the direction at every perihelion. For the family in Theorem 210.14 I still cannot tell you which radial calibration I have. Give me the angle swept to one known radial mark on the way out and I can.

Keep the same turning radii, central calibration and initial direction. Fix $0<x=m/p\le 1/16$ and $0<e<1$. On the outward passage mark the first occasion on which the areal radius reaches the harmonic mean of the two turning radii. By (210.11),

$$
\frac{2R_p R_a}{R_p+R_a}=p,\qquad
R(\chi)=\frac{p}{1+e\cos\chi}.
\qquad (210.40)
$$

The two passages through $p$ occur at $\chi=\pi/2$ and $3\pi/2$. The derivatives $dR/d\chi$ there are $pe$ and $-pe$. The sign selects the passage. I can find this mark from the turning radii without assuming that a quarter of the time has elapsed or that the azimuth has advanced by a right angle.

For the profiles (210.34) let $\Phi_\lambda$ be the unwrapped heliocentric angle swept from perihelion. Compare each angle with the reciprocal profile at the same radial mark.

$$
\Phi_\lambda(\chi)=\int_0^\chi D_\lambda(u)\,du,\qquad
F_\lambda(\chi)=\Phi_\lambda(\chi)-\Phi_0(\chi).
\qquad (210.41)
$$

**Theorem 210.16 (The angle retained before return).** For $|\lambda|\le 1$,

$$
\begin{aligned}
F_\lambda(\chi)&=\lambda x\,J_e(\sin\chi),\\
J_e(z)&=e(1-e^2)z+\frac{e^3}{3}z^3 .
\end{aligned}
\qquad (210.42)
$$

**Proof.** Integrate (210.36) from zero to $\chi$. The first term gives $e\sin\chi$. In the second use $\cos^3 u=(1-\sin^2 u)\cos u$. Its integral, including the coefficient, is $e^3(\sin\chi-\sin^3\chi/3)$. Subtract and multiply by $\lambda x$. $\square$

For $\lambda>0$ the angular difference grows until the outward crossing. There $q$ changes sign. From that mark to aphelion $q-q^3$ is negative. At aphelion the entire difference has already disappeared. It disappears again at the next perihelion. Even if I keep both turning directions, I have lost the comparison made on the way from one to the other.

## 210.20. Why choose that shell?

At $R=p$ every profile has $C_\lambda(x)=1$. Equation (210.36) gives exactly the same local angular ratio $d\phi/d\chi$ for every member of the family. **This is where the angles already swept differ most.**

**Theorem 210.17 (Greatest angular separation).** Define the positive angle

$$
g(x,e)=x e\left(1-\frac{2e^2}{3}\right).
\qquad (210.43)
$$

For two distinct parameters $\lambda,\mu$ in (210.34),

$$
\left|\Phi_\lambda(\chi)-\Phi_\mu(\chi)\right|
\le |\lambda-\mu|\,g(x,e).
\qquad (210.44)
$$

Equality holds exactly at the two passages through $R=p$ in each radial cycle. In particular,

$$
\begin{aligned}
\Phi_\lambda(\pi/2)-\Phi_0(\pi/2)
  &=\lambda x e\left(1-\frac{2e^2}{3}\right),\\
F_\lambda(3\pi/2)&=-F_\lambda(\pi/2).
\end{aligned}
\qquad (210.45)
$$

**Proof.** The polynomial $J_e$ is odd and strictly increasing. Its linear coefficient is positive and its cubic term is increasing. Hence $|J_e(z)|=J_e(|z|)$. For $z=\sin\chi$ the greatest value occurs exactly at $|\sin\chi|=1$. This is equivalent to $\cos\chi=0$, hence to $R=p$ by (210.40). Evaluate $xJ_e(1)$ and $xJ_e(-1)$ to obtain (210.43)–(210.45). $\square$

**Corollary 210.17.1 (One outward angle).** Within this family a single exact reading at the outward crossing recovers the parameter.

$$
\lambda=\frac{\Phi_\lambda(\pi/2)-\Phi_0(\pi/2)}{g(x,e)} .
\qquad (210.46)
$$

**Proof.** Divide the first equality of (210.45) by the positive gain. $\square$

Every interior mark with $\sin\chi\ne0$ retains the distinction. The two crossings give the largest separation for the same change in calibration. As $e$ goes to zero the gain vanishes. At a circle there is no outward passage to mark.

The family matters. One angle determines the coefficient of the specified change in (210.34). Recovering an arbitrary continuous profile calls for further readings, as in §210.17.

## 210.21. How many alternatives does the angle retain?

Label a finite collection of admissible calibrations by $i\in I$. Allow different labels to carry the same parameter $\lambda_i$. Write $n(y)$ for the number with $\lambda_i=y$. The question in R²D is how many of these realizations remain compatible with the distinction I carry into the next count.

**Theorem 210.18 (Count at a retained radial mark).** For $|y|\le 1$ let $M_\chi(y)$ count the labels giving the angle predicted by parameter $y$. Then

$$
M_\chi(y)=\left|\{i\in I:\Phi_{\lambda_i}(\chi)=\Phi_y(\chi)\}\right|
=\begin{cases}
|I| & \sin\chi=0,\\
n(y) & \sin\chi\ne0 .
\end{cases}
\qquad (210.47)
$$

Now give each label an outward and an inward occurrence. Subtract the corresponding reciprocal angle on each passage. Keep the signed difference and discard the passage label. The number of occurrences giving $y\,g(x,e)$ is

$$
M_{\rm both}(y)=n(y)+n(-y).
\qquad (210.48)
$$

**Proof.** In (210.42) every parameter multiplies the same $xJ_e(\sin\chi)$. This factor vanishes exactly at the turning marks. Elsewhere it cancels in the equality of two readings. At the outward crossing (210.45) selects $\lambda_i=y$. At the inward crossing it selects $\lambda_i=-y$. The two sets of occurrences are disjoint even at $y=0$. Add their counts. $\square$

Take three profiles with parameters $-1,0,1$. All three give the same aphelion and the same return. Only $1$ gives $+g$ on the way out. If I retain just the signed difference, $-1$ on the way in gives that same $+g$.

**Corollary 210.18.1 (Finite resolution).** Give each predicted outward angle a closed error interval of half-width $\epsilon\ge0$. The intervals are disjoint exactly when

$$
|\lambda-\mu|\,g(x,e)>2\epsilon .
\qquad (210.49)
$$

**Proof.** A reading within $\epsilon$ of both centers puts them at most $2\epsilon$ apart. Conversely, at that separation or less their midpoint belongs to both intervals. Apply (210.45). $\square$

## 210.22. What would I read at Mercury?

**Theorem 210.19 (Mercury’s outward crossing).** Use the nominal elements and central calibration in (210.29). The difference in swept heliocentric angle at the outward crossing for $\lambda=1$ relative to $\lambda=0$ satisfies

$$
\begin{aligned}
5.32067478&<10^9\,g_{\rm rad}<5.32067479,\\
1.0974679535&<g_{\rm mas}<1.0974679536 .
\end{aligned}
\qquad (210.50)
$$

**Proof.** Substitute $p=a(1-e^2)$ and $x=\mu_G/(c^2p)$ in (210.43). The inputs are rational. Multiply the result in radians by $648000000/\pi$ to obtain milliarcseconds, using the bounds on $\pi$ of §210.14. $\square$

The outward difference is **1.10 milliarcseconds** per unit change in $\lambda$. The inward difference has the opposite sign. The difference at the next perihelion is exactly zero.

This is a calculated separation between two profiles at one event. It contributes nothing to the advance per century. An observational comparison requires independently established turning radii, a common angular reference and a way to identify the outward passage. For this pair, (210.49) requires $\epsilon<g/2$, with $g/2\simeq0.548734$ milliarcseconds. No measured residual entered (210.50).

**What did closure carry?** At the next perihelion the same advance admits every profile in the family. Carry the angle swept to the outward mark as well and each distinct profile has its own reading. That single additional distinction changes the count.

### Formal verification

Lean checks the counts, clock and orbital comparisons, limits and numerical bounds. The crossing proofs cover both passages, the integral, its extremum, the count with and without direction, and finite resolution. The physical identification, geodesic law and turning radii enter as inputs.
