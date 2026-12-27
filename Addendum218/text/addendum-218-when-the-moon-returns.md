---
r2d_id: "addendum-218"
title: "R²D Addendum 218 — When the Moon Returns"
subtitle: "What changes in the enclosing One when the subordinate ones return?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 218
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

**I marked the position of a load. I let a muscle shorten. When the molecular switches returned, the load was higher. I marked the position of the Moon at perigee and waited for it to return. In the lunar comparison, where should I have put my mark on the load?**

## 218.1. Which mark returned?

Put a mark on Earth.

I can wait for the Moon to return to its nearest approach to Earth. I can wait for the Moon to return to the meridian through my mark. I can wait for the Moon to return to the same phase. For the third comparison I have to mark the Sun as well.

In [Addendum 215, §14](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md) I left the Moon at perigee. Leave it there for a moment. I want to make the other two comparisons first.

Count one lunar day between successive upper transits of the Moon across the meridian. Count one synodic month from new moon to new moon. Over many months how many of the first returns accompany one of the second?

| Reading | Lunar days per synodic month | Solar days per synodic month |
|:---|---:|---:|
| About 620 million years ago | $29.5\pm0.5$ | $30.5\pm0.5$ |
| Modern mean | $28.53$ | $29.53$ |

G. E. Williams [1] obtained the older lunar-day estimate by counting daily layers in the Reynella Siltstone of South Australia. The geological reading depends on the identification of those layers and of the tidal cycles in which they occur.

Why does adding one give the other column? During one complete phase cycle the Moon gains one turn on the Sun. Subtract each of their advances from the same terrestrial rotation. The difference between the two counts is one.

**I can cover every distance and still tell you what has shortened. There is about one fewer terrestrial return to the Moon per return of lunar phase.**

This is a comparison of two mean counts. It gives me neither a history between them nor the count per return to perigee.

## 218.2. Four, ten, sixteen and ten

Return to the four places of [215.1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md#L26-L54). Give them four, ten, sixteen and ten marks. Double every count. Now move one mark from the first place to the third. In a separate copy of the doubled record move one in the opposite direction.

| Assignment | First | Second | Third | Fourth | Effective fraction |
|:---|---:|---:|---:|---:|---:|
| Original | 4 | 10 | 16 | 10 | $32/41$ |
| Doubled | 8 | 20 | 32 | 20 | $32/41$ |
| First to third | 7 | 20 | 33 | 20 | $462/631$ |
| Third to first | 9 | 20 | 31 | 20 | $558/679$ |

Each of the last three records has eighty marks. I shall cover the four individual counts. Can you still tell which change I made?

**Proposition 218.1 (A change at fixed total).** Give the four places equal phase shares. Give them respectively $h-d,h,h+d,h$ clock marks, with integers $0\leq d<h$. The effective fraction is

$$
\beta_4^{\mathrm{pt}}=\frac{2(h^2-d^2)}{2h^2-d^2}.
\qquad (218.1)
$$

It is unchanged by common replication and decreases strictly as $d$ increases at fixed $h$.

**Proof.** Put $p_i=1/4$ and $u_i=k_i/(4h)$ in (215.6). The reciprocal fraction is $h[1/(h-d)+2/h+1/(h+d)]/4$. Invert. The loss from one is $d^2/(2h^2-d^2)$. $\square$

For arbitrary normalized lists $p_i,u_i$ with $u_i>0$, expansion gives

$$
\frac{1}{\beta}-1=\sum_i\frac{p_i^2}{u_i}-1
=\sum_i\frac{(p_i-u_i)^2}{u_i}.
\qquad (218.2)
$$

The three effective fractions answer my question before I draw an ellipse. If I now give the four places the sampled Kepler clock of (215.17), $d/h=e$. The four samples give $2(1-e^2)/(2-e^2)$. The whole turn, with the agreement required in Theorem 215.4, gives

$$
\beta=\frac{\mathcal A_{\mathrm{orb}}}{\pi a^2}
=\sqrt{1-e^2},\qquad s_\pm=\frac{1\pm\beta}{2}.
\qquad (218.3)
$$

At $d/h=3/5$ I again have $32/41$ at four places and $4/5$ over the turn. I shall use the latter comparison for the Moon.

## 218.3. Did the orbit simply enlarge?

Now let the Moon return to perigee. In a lunar laser ranging solution, J. G. Williams, Boggs and Ratcliff [2] reported the following secular changes of the mean orbit.

| Quantity | Change per year |
|:---|---:|
| Perigee distance | $+30.4$ mm |
| Semimajor axis | $+38.30\pm0.09$ mm |
| Apogee distance | $+46.2$ mm |
| Eccentricity | $+(1.50\pm0.10)\times10^{-11}$ |

Would unequal changes of the two distances have established a change of form? Double four and sixteen. I have added four at one end and sixteen at the other. I still have the same form.

Let $r_p=a(1-e)$ and $r_a=a(1+e)$. Take the sum and the difference of the first and third rates. I obtain

$$
\dot a=\frac{\dot r_a+\dot r_p}{2},\qquad
a\dot e=\frac{\dot r_a-\dot r_p}{2}-e\dot a.
\qquad (218.4)
$$

The half difference is $7.9$ mm per year. At $e=0.0549$ [3], enlargement at fixed form accounts for only $2.10$ mm per year of it. The remainder, about $5.8$ mm per year, reads the change of form in units of length. The rounded end rates and the eccentricity rate come from the same solution.

Now cover the distances again. From (218.3),

$$
\dot\beta=-\frac{e}{\beta}\dot e
\simeq-8.25\times10^{-13}\ \mathrm{yr}^{-1},\qquad
\dot s_-=-\frac{\dot\beta}{2}
\simeq4.12\times10^{-13}\ \mathrm{yr}^{-1}.
\qquad (218.5)
$$

On this calibration the area increases while its fraction of the reference circle decreases. The phase marks become slightly less evenly distributed against the clock by (218.2).

I have applied a fitted slow change to a family of Kepler ellipses. The Sun produces much larger variations between individual lunar returns [3]. I could not read (218.5) by subtracting two successive perigee distances.

In 215.9 I recovered two contributions to one orbital form. I have now measured a change in both. **Have I read anything on the terrestrial side of the comparison?**

## 218.4. What did I lose by waiting for perigee?

Keep three marks. Let $\theta$ measure terrestrial rotation, $L$ lunar mean longitude and $\ell$ lunar mean anomaly measured from perigee. The latter advances uniformly in time on a fixed Kepler ellipse. In 215 the auxiliary circle was marked by the eccentric anomaly $E$. In that comparison $\ell=E-e\sin E$.

Consider two semidiurnal tides. The phase arguments of $M_2$ and $N_2$ in [4, Table 1] are

$$
2\theta-2L,\qquad 2\theta-2L-\ell.
\qquad (218.6)
$$

Give me both quadratures of the response and let me remove the common phase $2\theta-2L$. Keep only these two terms with fixed complex coefficients $z_0,z_1$. The remaining reading is

$$
Z(\ell)=z_0+z_1\exp(-i\ell).
\qquad (218.7)
$$

**Proposition 218.2 (The opposite mark).** At every mean perigee I can exchange $(z_0,z_1)$ for $(z_0+c,z_1-c)$ without changing the reading. One further reading at mean apogee, together with the perigee reading, fixes both coefficients.

**Proof.** I have $Z(0)=z_0+z_1$ and $Z(\pi)=z_0-z_1$. Add and subtract. $\square$

Suppose the reading at perigee is ten. I can give you either of the following records, with real coefficients for simplicity.

| $z_0$ | $z_1$ | Perigee | Apogee |
|---:|---:|---:|---:|
| 6 | 4 | 10 | 2 |
| 8 | 2 | 10 | 6 |

Why did I choose the opposite mark? Subtract the first reading from a second taken an angle $\delta$ farther along in mean anomaly. The coefficient of $z_1$ in the difference has magnitude

$$
\lvert\exp(-i\delta)-1\rvert=2\lvert\sin(\delta/2)\rvert.
\qquad (218.7a)
$$

Any distinct phase will do in an exact comparison. The opposite mark gives the largest separation for a given exchange of the two coefficients. Repeating the first mark gives zero separation, however many times I repeat it.

I chose the return to perigee because it marked the completion of the radial excursion. **At that very mark I lost the distinction between the two phase factors.** I could restore it by keeping part of the excursion I had agreed to replace by one return.

I required the complex response, the common reference and the two-term prescription. A pair of water heights at one station would not give me these readings.

## 218.5. What did I require to occur together?

Before assigning a force or a displacement, let $x,y,z$ count signed changes in whole turns of $L,\ell,\theta$. Reverse the overall sign in (218.6). For $r=0,1$ keep the unwrapped count

$$
w_r(x,y,z)=2x+ry-2z.
\qquad (218.8)
$$

A substitution is balanced if it leaves that count unchanged. Returning to the same angle modulo a turn would allow every integer substitution. I want to keep how many turns were made.

**Theorem 218.3 (One joint count).** An additive signed reading $D=Ax+By+Cz$ assigns equal values to every two triples with equal $w_r$ if and only if

$$
A+C=0,\qquad 2B=rA.
\qquad (218.9)
$$

**Proof.** Compare the origin with $(1,0,1)$ and $(-r,2,0)$. Both have zero winding. Their readings give (218.9). Conversely substitution gives $2D=A w_r$ for every triple. $\square$

For $M_2$ I can replace one radial count by any other and keep the same comparison. For $N_2$ two added radial turns require, at fixed terrestrial count, one fewer turn of lunar longitude. These are substitutions in the comparison. No assertion has been made that an actual Moon can be given an extra turn at will.

The enclosing comparison has fixed the proportions of the coefficients before I have specified the value or even the sign of one of them. In particular it admits $A=B=C=0$.

Can I recover the separate contributions to a sum of these joint counts? Give the two rows $(2,0,-2)$ and $(2,1,-2)$ the weights $u,v$. Their sum has coefficients $(2u+2v,v,-2u-2v)$. Its second entry gives $v$ and its first then gives $u$.

Allow one more row in this counting example. Let it compare two radial marks in place of one.

$$
2(2,1,-2)=(2,0,-2)+(2,2,-2).
\qquad (218.9a)
$$

I could have given you two copies of the middle comparison or one copy of each of the others. The same three readings that determined both weights in the first catalogue fail in the second.

I added the third row to exhibit the limitation of an inverse. In §218.9 I shall make the same test with four constituents of the lunar tide.

## 218.6. What changes with the smaller share?

In [Addendum 159, §3](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-159-bound-closure-compatibility-occurs-before-physical-coupling.md#L111-L164) I read the complete action $\mathcal I$ of a relative Kepler orbit from its geometry and clock. Take a prograde planar ellipse with fixed reduced mass $m_r$ and common Kepler parameter $\mu$. Write $G$ for the magnitude of orbital angular momentum. By (215.14),

$$
\mathcal I=m_r\sqrt{\mu a},\qquad
G=2m_r\dot{\mathcal A}=\beta\mathcal I .
\qquad (218.10)
$$

**Proposition 218.4 (The action of the radial excursion).** In this calibration the radial action $J_r$ is twice the smaller share of (218.3) times the complete action.

**Proof.** In polar coordinates split $\oint \mathbf p\cdot d\mathbf r/(2\pi)$ into the radial and angular integrals. The angular integral is $\oint G\,d\phi/(2\pi)=G$. Thus

$$
\boxed{J_r=\mathcal I-G=(1-\beta)\mathcal I=2s_-\mathcal I.}
\qquad (218.11)
$$

$\square$

Which of these readings accompanies each of my three marks? Write $\varpi=L-\ell$ for longitude of perigee and $S$ for terrestrial spin action. With the planar Delaunay calibration [5],

$$
\mathcal I\,d\ell+G\,d\varpi+S\,d\theta
=G\,dL+J_r\,d\ell+S\,d\theta.
\qquad (218.12)
$$

Now supply a physical hypothesis. For one resolved term take the generalized exchange to act through $2L+r\ell-2\theta$ alone. Varying that phase gives the coefficients $2,r,-2$ in (218.12). A lagged response can supply a nonzero mean exchange. Write its signed multiplier as $\gamma$.

$$
(\dot G,\dot J_r,\dot S)=\gamma(2,r,-2),\qquad
\dot{\mathcal I}=(2+r)\gamma .
\qquad (218.13)
$$

Hold the multiplier positive. Does the radial share increase whenever the radial action increases? Differentiate (218.11).

$$
2\mathcal I\,\dot s_-=\dot J_r-2s_-\dot{\mathcal I}
=\gamma[r-2s_-(2+r)].
\qquad (218.13a)
$$

For $M_2$ the radial action stays fixed while $\mathcal I$ increases. The smaller *fraction* then decreases on a noncircular ellipse. For $N_2$ one third of the increase in $\mathcal I$ goes into $J_r$. The fraction increases precisely when $J_r/\mathcal I<1/3$.

Both terms can enlarge the orbit. They can change the smaller share in opposite directions. I have given neither share the meaning of heat.

## 218.7. Can I recover the area by changing the orbit?

For the moment let me measure a change in eccentricity per unit change in semimajor axis separately for the two terms at the same orbit. Call these readings $D_0,D_1$. Take $0<e<1$ and both scale rates nonzero.

**Theorem 218.5 (Two changes of one form).** In (218.10)–(218.13),

$$
D_r=\frac{\dot e_r}{\dot a_r}
=\frac{\beta}{2ae}\left(\beta-\frac{2}{2+r}\right).
\qquad (218.14)
$$

More generally, let $D_r=K(\beta-2/(2+r))$ with the same nonzero $K$ for the two readings. Their ratio $R=D_1/D_0$ determines the normalized area and the smaller share.

$$
\boxed{\displaystyle
\beta=1-\frac{1}{3(1-R)},\qquad
s_-=\frac{1}{6(1-R)}.}
\qquad (218.15)
$$

**Proof.** Differentiate $G=\beta\mathcal I$ using $d\mathcal I/\mathcal I=da/(2a)$ and $d\beta=-e\,de/\beta$. Divide by $d\mathcal I$ and use (218.13) to obtain

$$
\frac{2}{2+r}=\beta-\frac{2ae}{\beta}D_r .
\qquad (218.16)
$$

This proves (218.14). In the general comparison $D_1-D_0=K/3$ and $D_0=-K(1-\beta)$. Divide and solve. $\square$

**Corollary 218.5.1 (Which ratios can I offer?).** A finite signed ratio $R$ is possible in this comparison for a noncircular, nondegenerate ellipse exactly when $R<2/3$.

**Proof.** As $\beta$ increases from zero to one, $(\beta-2/3)/(\beta-1)$ decreases from $2/3$ without lower bound. Conversely (218.15) then gives $0<\beta<1$. Take $e=\sqrt{1-\beta^2}$. $\square$

Suppose I give you only the integer $-220$ as the exact ratio. You can give me $\beta=662/663$ and $s_-=1/1326$. I could have changed the units of length or the common duration of the observations. I could even have used any differentiable change of scale $a\mapsto f(a)$ and of form $e\mapsto g(e)$ with both derivatives nonzero. At one orbit both slopes acquire the same multiplier $g'(e)/f'(a)$.

**The change read in one comparison has become the reference against which I read the other.**

## 218.8. Would a different terrestrial mark give the same area?

Read the Moon against the two diurnal tides $O_1,Q_1$ as well. The four arguments have the form $m\theta-2L-r\ell$. Here $m=2,1$ is the terrestrial order and $r=0,1$ counts the extra radial mark. The last two columns below are selected contributions to present secular rates in the model of Daher and coauthors [4, Tables 1 and 6].

| Term | $m$ | $r$ | Tidal argument | $\dot a$ (mm/yr) | $\dot e$ ($10^{-12}$/yr) |
|:---|---:|---:|:---|---:|---:|
| $M_2$ | 2 | 0 | $2\theta-2L$ | 31.3 | $-1.11$ |
| $N_2$ | 2 | 1 | $2\theta-2L-\ell$ | 2.23 | $+17.4$ |
| $O_1$ | 1 | 0 | $\theta-2L$ | 4.98 | $-0.176$ |
| $Q_1$ | 1 | 1 | $\theta-2L-\ell$ | 0.283 | $+2.20$ |

The term that contributes most to recession, $M_2$, reduces the eccentricity. The much smaller recession contribution from $N_2$ accompanies an increase in eccentricity. Do I get the same comparison at the other terrestrial order? I cannot simply give a tilted Earth and Moon the planar exchange of (218.13).

For these four arguments [4] gives the two orbital integers $j_M=2+r$ and $j_W=2$. Keep the westward terms retained there. In their equations (31) and (32) the same constituent strength multiplies $j_M$ in the first reading and $j_M\beta^2-j_W\beta$ in the second. Divide the second rate by the first. I get

$$
D_{m,r}=K\left(\beta-\frac{2}{2+r}\right),\qquad
K=\frac{S_E}{S_A}\frac{\beta}{2ae}.
\qquad (218.17)
$$

The corrections $S_E,S_A$ of [4, equations (34) and (21)] are common at the chosen state. They cancel in each comparison of slopes. The strength of each term has already cancelled within its own slope.

| Two readings | Ratio $R$ | Recovered $\beta$ | Recovered $e$ |
|:---|---:|---:|---:|
| $D_{N_2}/D_{M_2}$ | $-220.02$ | $0.99849$ | $0.0549$ |
| $D_{Q_1}/D_{O_1}$ | $-219.96$ | $0.99849$ | $0.0549$ |

For example, the first ratio is $(17.4/2.23)/(-1.11/31.3)$. The last digits depend on rounding. I have recovered the form used in calculating the rates. An independent test requires separate estimates of the rates that leave (218.17) free to fail. The four contributions are part of one tidal model. Their sum need not reproduce the ranging solution of §218.3.

In 215 I covered the distances and kept the clock and directions. Here I covered the ellipse and kept two ways of changing it. Both gave me its normalized area.

## 218.9. Which two did I put together?

Now I shall let you keep all three marks and ask you to tell me which comparisons I made.

In the order $L,\ell,\theta$ the signed coefficients of $2L+r\ell-m\theta$ are $(2,r,-m)$. Put one copy of $M_2$ with one of $Q_1$. In a second record put one copy of $N_2$ with one of $O_1$. Add the coefficients.

$$
(2,0,-2)+(2,1,-1)=(2,1,-2)+(2,0,-1)=(4,1,-3).
\qquad (218.18)
$$

In each record I used one diurnal term, one semidiurnal term and one extra radial mark. **Which terrestrial term accompanied that radial mark?**

Give the four places the weights below. For the moment use nonnegative integers.

| | No extra radial mark | One extra radial mark | Total |
|:---|---:|---:|---:|
| Semidiurnal | $u$ | $v$ | $u+v$ |
| Diurnal | $w$ | $z$ | $w+z$ |
| Total | $u+w$ | $v+z$ | $u+v+w+z$ |

**Theorem 218.6 (The lost correspondence).** Keeping the three coefficient totals

$$
X=2(u+v+w+z),\qquad Y=v+z,\qquad Z=-2(u+v)-w-z
\qquad (218.19)
$$

is equivalent to keeping all row and column totals. Every assignment with the same readings has the form

$$
(u+k,\ v-k,\ w-k,\ z+k),\qquad
-\min(u,z)\leq k\leq\min(v,w).
\qquad (218.20)
$$

There are $1+\min(u,z)+\min(v,w)$ integer assignments. Any one specified entry fixes the other three.

**Proof.** The grand total is $X/2$. The first row sums to $-Z-X/2$ and the second column to $Y$. Subtraction gives the remaining margins. Conversely the margins give (218.19). Increase the first entry by $k$. Preserving its row and column subtracts $k$ at the two adjacent places. Preserving the remaining row adds $k$ at the last place. Nonnegativity gives the two bounds. Count both endpoints. $\square$

Let each row and each column sum to four. All five tables $(x,4-x,4-x,x)$, $x=0,1,2,3,4$, have readings $(16,4,-12)$. With real weights the same proof gives the whole interval. A further physical restriction can reduce the interval.

In [Addendum 214, §4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md#L78-L86) I asked which returns had to occur together. Here I can specify exactly what a record loses when it retains how often each mark occurs and discards its partner.

## 218.10. What if I also measure Earth’s slowing?

Counting phase coefficients is one thing. Measuring the rate of change of a day is another. I need to establish that the two comparisons have the same ambiguity.

Keep the same physical state. Isolate the four terms of §218.8 and hold all other contributions fixed. For each term define its weight by

$$
t_{m,r}=\frac{\dot a_{m,r}}{2+r},\qquad
(u,v,w,z)=(t_{2,0},t_{2,1},t_{1,0},t_{1,1}).
\qquad (218.21)
$$

I have now given a weight the dimensions of velocity. These weights differ from the heights of tides and from the numbers of elapsed orbits.

**Theorem 218.7 (Three physical readings).** Under the specified tidal calibration let $A,E,B$ denote the four terms’ summed contributions to $\dot a,\dot e,\dot\omega_E$, respectively, where $\omega_E$ is Earth’s rotation rate. There is a common $H>0$ such that

$$
A=X+Y,\qquad E=K[\beta(X+Y)-X],\qquad B=HZ.
\qquad (218.22)
$$

For fixed $\beta,K,H$ with $K\ne0$, the three rates determine exactly the three totals in (218.19).

**Proof.** Each term gives $(2+r)t_{m,r}$ in $A$ and $K[(2+r)\beta-2]t_{m,r}$ in $E$ by (218.17). In [4, equations (15) and (31)] compare the multipliers of the same squared angular factor and lag response. After removing $j_M$ in (31), their ratios in magnitude are

$$
\frac{1}{3/4}=\frac43\quad(m=2),\qquad
\frac{2}{3}=\frac23\quad(m=1).
\qquad (218.23)
$$

All four orbital arguments are nonconstant. The special factor for a zero argument in (15) is absent. Absorb the common positive prefactor ratio times $2/3$ into $H$. The contribution to the spin rate derivative is $-H m t_{m,r}$. Sum and invert.

$$
X=\beta A-E/K,\qquad Y=A-X,\qquad Z=B/H .
\qquad (218.24)
$$

$\square$

Thus I can give you the recession, the change in eccentricity and the slowing of Earth. If the four weights are independently unknown, the same exchange (218.20) survives. Prescribing the response of each tide would supply additional information. The theorem concerns what one can infer from the three totals alone.

## 218.11. Would a heat measurement tell me?

In muscle I can measure heat as well as shortening. In [215.2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md#L55-L86) the heat rate I assigned to shortening was $a_H V$. At active isometric stall $V=0$. I could still measure heat. Which heat I measured mattered.

**Theorem 218.8 (Which fourth reading?).** Suppose at least two tables are admitted by (218.20). A fourth linear reading $W=c_1u+c_2v+c_3w+c_4z$ distinguishes every table in the comparison exactly when

$$
c_1-c_2-c_3+c_4\ne0.
\qquad (218.25)
$$

**Proof.** Substitute (218.20). The difference is $k(c_1-c_2-c_3+c_4)$. $\square$

Now let $P_{m,r}$ be the tidal power dissipated in Earth for one of the four terms. Use the same model and the same terms as in Theorem 218.7. Write $G_N$ for the gravitational constant, $M_E,M_M$ for the masses and $n$ for lunar mean motion. Define

$$
g=\frac{G_NM_EM_M}{2a^2},\qquad
f=g\frac{\omega_E}{n S_A}.
\qquad (218.26)
$$

**Corollary 218.8.1 (Total and resolved dissipation).** The total dissipated power of the four terms is already fixed by the three readings in (218.22). Either one of the two order subtotals, measured independently, resolves the remaining exchange.

**Proof.** In [4] divide the individual powers in (20) and (22) by the corresponding $t_{m,r}$ from (31). The angular and lag factors cancel. The two numerical ratios are $(3/16)/(3/4)=1/4$ and $(3/4)/3=1/4$. The remaining frequency factor is $m\omega_E-(2+r)nS_A$. Including the common dimensional factors gives

$$
P_{m,r}=[mf-(2+r)g]t_{m,r}.
\qquad (218.27)
$$

The product also holds for a vanishing response. Sum to obtain $P=-fZ-g(X+Y)$. Let $P_2$ denote the $M_2,N_2$ subtotal and $P_1$ the $O_1,Q_1$ subtotal. Under (218.20),

$$
\boxed{\Delta P=0,\qquad \Delta P_2=gk,\qquad \Delta P_1=-gk.}
\qquad (218.28)
$$

Since $g>0$, either subtotal fixes $k$. $\square$

I could have measured the weight of one constituent. Instead I kept two contributions separate whose changes cancelled in the total. Each contribution still included two constituents.

## 218.12. How much heat would I have to distinguish?

Give me the four rounded recession rates of §218.8. Divide each by $2+r$ to obtain the weights. In units of $1/3000$ mm per year they are exactly

$$
(u,v,w,z)=(46950,2230,7470,283).
\qquad (218.29)
$$

I can take $k$ anywhere from $-283$ to $2230$ in these units. Take $k=1500$, or $0.5$ mm per year. Make the exchange and multiply back by $2+r$.

| Contribution to $\dot a$ (mm/yr) | From the published table | After the exchange |
|:---|---:|---:|
| $M_2$ | 31.300 | 32.300 |
| $N_2$ | 2.230 | 0.730 |
| $O_1$ | 4.980 | 3.980 |
| $Q_1$ | 0.283 | 1.783 |
| **Four-term sum** | **38.793** | **38.793** |

At the stated unit both assignments give $(X,Y,Z)=(113866,2513,-106113)$. The same three totals give the same eccentricity change and rotational slowing under (218.22). For this comparison I calculate both sets of rates from the same fixed coefficients. The printed values of the other rates in [4] have their own rounding.

For a numerical scale take $a=384400$ km [6]. With the JPL values [7] $\mu_E=398600.435507$ and $\mu_M=4902.800118$ in $\mathrm{km^3\,s^{-2}}$, $G_N=6.67430\times10^{-11}$ in SI units and a Julian year of $31557600$ seconds, (218.28) gives

$$
\Delta P_2
=\frac{\mu_E\mu_M}{2G_Na^2}\,k
\simeq +1.57\times10^9\ \mathrm W .
\qquad (218.30)
$$

Here I used metres and seconds throughout the evaluation. The diurnal contribution decreases by the same $1.57$ GW. An arbitrarily accurate total would miss the exchange.

I constructed the right-hand column at the same state. I have made no second fit to the Moon. A relation imposed between tidal responses can exclude it. To make the proposed comparison physically, I would have to separate the selected terms from other dissipation in the same bands and resolve the difference with the uncertainties of that separation included.

**I knew how much was dissipated. I still had to ask which returns were represented in the heat I measured.**

## 218.13. Where did I put the mark on the load?

With the load held fixed the molecular switches can return. With the load free to rise the switches can return. Their return alone could never have told me that I had lifted the load.

I put a mark on Earth. Against the lunar phase cycle it let me read a change in how many terrestrial returns to the Moon count together. I put marks at the two ends of the lunar excursion. Their rates of change let me remove the contribution of enlargement from the change in their separation.

Then I gave you the changes in scale, form and terrestrial rotation. I even gave you the total dissipation. You still could not tell me which terrestrial tide accompanied the additional radial mark.

I let you keep the semidiurnal contribution to the dissipation separate. Now you could tell me how much of each of the four terms I had used.

**Where I have to put the mark depends on which enclosing change I propose to read.**

There is a further distinction. In [Part III, §§8.16–19](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-iii.md#L3955-L4024) and (215.32) I wrote

$$
\Delta A_{\mathrm{orb}}N_{\mathrm{orb}}
=C_G\lambda_G N_{\chi_G},\qquad
C_G=C_G^{\mathrm{out}}+C_G^\Phi .
\qquad (218.31)
$$

I have assigned neither the change in $\beta$ nor the heat in (218.28) to the residual closure asymmetry $\Delta A_{\mathrm{orb}}$. Even a known product on the right would leave the count open if the contribution per occurrence were unknown. Theorem 215.11 supplied that example. [Part III, §8.26](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-iii.md#L4142-L4152) also admits reciprocal orbital closure.

For the Earth and Moon I can read a transfer of angular momentum from terrestrial rotation to the orbit and dissipation in the tides [2,4]. To read renewal I would also have to identify what replaces the capacity expended in that transfer. Another alignment can occur while the capacity changes.

I can now answer the question with which I ended Addendum 215.

**Across repeated lunar returns in the present Earth–Moon system, what changes is the correspondence among terrestrial rotation, lunar revolution and radial excursion.**

What persists in this comparison is the capacity of the enclosing One to realize change through the recurrence of the subordinate ones. The enclosing One determines which changes they can realize together and what counts as a return. A subordinate return establishes neither the return of that One nor the renewal of what sustains it.

**The Moon can return to perigee in a changed Earth–Moon relationship.**

### Sources

1. G. E. Williams, [Precambrian length of day and the validity of tidal rhythmite paleotidal values](https://doi.org/10.1029/97GL00234), *Geophysical Research Letters* **24** (1997), 421–424. See pp. 422–423 and Table 1.
2. J. G. Williams, D. H. Boggs and J. T. Ratcliff, [Lunar Tidal Recession](https://www.hou.usra.edu/meetings/lpsc2016/pdf/1096.pdf), 47th Lunar and Planetary Science Conference (2016), abstract 1096. The rates in §218.3 are from the second ranging solution.
3. NASA, [Eclipses and the Moon’s Orbit](https://eclipse.gsfc.nasa.gov/SEhelp/moonorbit.html). Mean eccentricity, lunar months and variations of the anomalistic month.
4. H. Daher et al., [Long-Term Earth-Moon Evolution With High-Level Orbit and Ocean Tide Models](https://doi.org/10.1029/2021JE006875), *Journal of Geophysical Research: Planets* **126** (2021), e2021JE006875. See [Table 1](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=8), [equations (15)–(34)](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=15) and [Table 6](https://web.stanford.edu/~fringer/publications/daher-etal-jgr-earth-2021.pdf#page=26).
5. R. Malhotra, [Orbital Resonances in Planetary Systems](https://eolss.net/Sample-Chapters/C01/E6-119-55-12.pdf#page=2), *Encyclopedia of Life Support Systems*, Celestial Mechanics, equation (3).
6. NASA, [Compare Earth and the Moon](https://science.nasa.gov/moon/by-the-numbers/). The mean distance supplies a nominal scale for (218.30).
7. Jet Propulsion Laboratory, [Astrodynamic Parameters](https://ssd.jpl.nasa.gov/astro_par.html). Gravitational parameters, gravitational constant and Julian year.

### Formal verification

Lean checks the four-place fraction, balanced substitutions, recovery from opposite marks, the inverse for two slopes with denominators cleared, the complete family of tables with equal readings, the calibrated linear transformation, and the criterion for an additional reading to recover the pairing. It checks the invariance of the total power and the opposite changes of the two subtotals in scaled integer form.

The passage to continuous clocks, the action calibration, the differential comparisons and the identification of tidal coefficients are developed in the text. Numerical checks reproduce the tables and the constructed exchange. The identification of an enclosing gravitational occurrence and the measurement of replenishment remain separate physical questions.
