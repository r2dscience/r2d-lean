---
r2d_id: "addendum-215"
title: "R²D Addendum 215 — The Form of an Orbit"
subtitle: "How much of an ellipse can I recover without measuring a distance?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 215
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

**I gave you the four counts with which I began Addendum 209. You told me the ratio of the minor axis to the major axis was $4/5$. I repeated the comparison I made in muscle and got $32/41$. Which of us counted the ellipse?**

## 215.1. Four, ten, sixteen and ten

Give the four places on a clock four, ten, sixteen and ten distinguishable marks. I have forty marks. Give each place eighty labels and distribute them equally among its marks. At the first place I have twenty labels per mark. At the opposite place I have five.

Make a second copy of the list. Which pairs shall I count as agreeing? I require the two labels to occupy the same one of the forty marks. At the first place any one of twenty labels can accompany any one of twenty at the same mark. There are four such marks.

| Place | Marks | Labels per mark | Agreeing pairs |
|:---|---:|---:|---:|
| First | 4 | 20 | 1,600 |
| Second | 10 | 8 | 640 |
| Third | 16 | 5 | 400 |
| Fourth | 10 | 8 | 640 |
| **Whole** | **40** | | **3,280** |

Of $320^2$ ordered pairs, $3{,}280$ agree. The reciprocal of their fraction gives the effective number of marks in [Addendum 213, §9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md). Compare that number with forty. I obtain

$$
\beta_4=\frac{320^2}{40\cdot3{,}280}=\frac{32}{41}.
\qquad (215.1)
$$

Had I required agreement only on one of the four places, I would have counted $4\cdot80^2$ agreeing pairs. The effective number of places would be four. Relative to four I would have read one.

In [Addendum 209, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md) the four readings came from an ellipse with semiaxes ten and eight. Four and sixteen were the distances at the two ends of the major axis. What authorized me to count them as marks on a clock?

## 215.2. Which side of Hill’s equation did Kepler read?

In muscle I could change the force against which the preparation shortened. I could measure the shortening and the heat. I could also ask which change in the working body accompanied the shortening [1–3].

In [Addendum 165, §8](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md) I wrote the two readings of the recurrence-weighted constraint law as

$$
(F_0-F)dr=(F+a_H)V.
\qquad (215.2)
$$

Here $F_0$ is isometric force, $F$ the load, $V$ shortening velocity and $a_H V$ the rate of shortening heat. The displacement $d$ and matched recurrence rate $r$ give the local reading $dr$. Take $dr=b_H$ and $a_H$ constant over one Hill curve. At zero load the velocity is $V_0$. Put $f=F/F_0$, $v=V/V_0$ and $\alpha=a_H/F_0$. At an interior point,

$$
\alpha=\frac{b_H}{V_0}=\frac{fv}{1-f-v}.
\qquad (215.3)
$$

Substitution of $F=0$ in (215.2) gives the first equality. Dividing (215.2) by $F_0 V_0$ gives the second. I can obtain $\alpha$ from one interior reading and the two endpoints. I can test that value at every other load. Double $d$ and halve $r$. Every point on the curve remains where it was. Reading the displacement and recurrence separately required another comparison.

In Addendum 213, §10, I gave occupancy class $k$ the interval $d_k=dp_k$ and recurrence weight $p_k$. For $N$ sites and unloaded recurrence rate $r_0$, $d_{\mathrm{eff}}=\sum_k p_kd_k$ and $V_0=Nr_0d_{\mathrm{eff}}$ then give

$$
\frac{a_H}{F_0}=\frac{1}{N\sum_{k=0}^{N}p_k^2}.
\qquad (215.4)
$$

There are $N+1$ occupancy classes. The denominator in (215.4) counts $N$ sites. The interval assignment and the recurrence weighting are physical hypotheses. Their product is what supplied the square.

In [Part III, §§8.8–10](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-iii.md#L3818-L3864), Kepler’s second law gives the orbital reading of distinguishability together with recurrence. For a period $T$ and semiaxes $a,b$,

$$
dr\quad\longleftrightarrow\quad\frac{\pi ab}{T}.
\qquad (215.5)
$$

A displacement per return and an area per return have different units. They occupy the same place in this comparison. Kepler’s first law gives the form of the return. His third compares the periods of a family. **Where in that family have I varied a load and independently read the enclosing shortening?**

## 215.3. What does agreement count?

At boundary $n$ the correspondence $\pi_n$ specifies which labels count as one reading. Give cell $i$ the $k_i=|\pi_n^{-1}(i)|$ phase labels compatible with it. Let $n_i>0$ count its reference marks. Write $K=\sum_i k_i>0$, $L=\sum_i n_i$, $p_i=k_i/K$ and $u_i=n_i/L$. The enclosing comparison has already specified the cells and which reference marks go with each. No mark has yet been assigned a duration.

Admit every ordered pair of labels from two copies. At one mark, $k$ labels give $k^2$ agreements. What should I count when $k$ labels occupy $n$ marks?

**Theorem 215.1 (Equal subdivision).** Suppose a cell contributes $k^2 h(n)$ and $(sk,sn)$ contributes as much as $s$ identical cells $(k,n)$. With $h(1)=1$ the unique weighting is $h(n)=1/n$.

**Proof.** For $k>0$ the requirement gives $s^2 h(sn)=s h(n)$. Set $n=1$. Substitution proves the converse. $\square$

If $n$ divides $k$, equal distribution gives $n(k/n)^2$ directly. For a rational comparison I can replicate the entire list of labels before distributing it. The common square of the replication factor cancels on normalization. I have stipulated an equal distribution within each unresolved cell. The actual marks can disclose a different one.

**Definition 215.1.** Let $\beta$ be the effective fraction of reference marks and $g_i^*$ the share of all agreements assigned to cell $i$. Then

$$
\boxed{\displaystyle
\beta=\left(\sum_i\frac{p_i^2}{u_i}\right)^{-1},\qquad
g_i^*=\beta\frac{p_i^2}{u_i}.}
\qquad (215.6)
$$

Indeed $\beta=K^2/(L\sum_i k_i^2/n_i)$. For $M$ equal cells the two readings reduce to

$$
\beta=\frac{1}{M\sum_i p_i^2},\qquad
g_i^*=\frac{p_i^2}{\sum_j p_j^2}.
\qquad (215.7)
$$

Applied to $M=N+1$ occupancy classes with equal reference weights, (215.7) gives $\alpha=(N+1)\beta/N$ under (215.4).

Two copies of a catalogue need not be two successive occurrences. In *What Must Occur Together?* (Addendum 214, §4) I distinguished the permitted replacement from the requirement that the replacements occur together. Here the product specifies which pairs I admit to the comparison. I have assumed no independence of successive orbits.

## 215.4. Can I recover the labels I covered?

Cover the third column of the opening table. Give me the fractions $u_i$ of marks and the fractions $g_i$ of agreements. I can now ask which list of phase labels would have given both.

**Theorem 215.2 (The inverse comparison).** For $u_i>0$, $g_i\geq0$ and $\sum u_i=\sum g_i=1$, exactly one nonnegative normalized profile gives $g_i^*=g_i$. It is

$$
\boxed{\displaystyle
p_i=\frac{\sqrt{u_i g_i}}{\sum_j\sqrt{u_jg_j}},\qquad
\beta=\left(\sum_j\sqrt{u_jg_j}\right)^2.}
\qquad (215.8)
$$

**Proof.** Equation (215.6) gives $\sqrt{u_i g_i}=\sqrt\beta\,p_i$. Sum, divide and substitute back. Cauchy–Schwarz gives $0<\beta\leq1$, with equality at one exactly for $g_i=u_i$ for every $i$. $\square$

I can give this answer for *any* two such profiles. To test the proposed relationship I must have a third reading that I did not obtain by solving for it.

**Theorem 215.3 (When the answer is a count).** Let $u_i=n_i/L$ and $g_i=c_i/J$ with integer counts, $J=\sum_i c_i>0$. Put $X_i=n_i c_i$ and choose $X_0>0$. A finite phase catalogue gives these shares exactly if and only if every $X_0X_i$ is a perfect square. In that case I can take

$$
r_i=\sqrt{X_0X_i},\qquad p_i=\frac{r_i}{\sum_j r_j},\qquad
\beta=\frac{(\sum_j r_j)^2}{X_0 L J}.
\qquad (215.9)
$$

**Proof.** If integer counts $k_i$ realize the shares, (215.8) gives $\sqrt{X_0X_i}=X_0 k_i/k_0$. A rational square root of an integer is an integer, by writing the fraction in lowest terms. Conversely the indicated integers $r_i$ give (215.8). A common replication allows equal distribution over the marks. $\square$

Use $n=(4,10,16,10)$ and $c=(20,8,5,8)$, cancelling eighty from the last column. The four products are all eighty. The four values of $r_i$ are therefore eighty. I have recovered the opening assignment.

Give two places one mark each and the agreement counts one and two. I get the unique ratio $1:\sqrt2$. No finite replication of one list of integer labels gives that answer.

**Corollary 215.3.1 (One place relative to the whole).** At a place with $g_i>0$ the clock share per unit phase obeys

$$
\left(\frac{u_i}{p_i}\right)^2=\beta\,\frac{u_i}{g_i}.
\qquad (215.9a)
$$

**Proof.** Multiply (215.6) by $u_i$ and use $g_i=g_i^*$. $\square$

I can compare the clock and the agreements at one place. To put that place on the scale of the whole comparison, I also need $\beta$.

## 215.5. Which clock gives Kepler’s second law?

Keep three readings of one complete traversal. Mark the ellipse by projection from the auxiliary circle. Let $E$ be the angle on that circle, the eccentric anomaly. At the focus read the unwrapped angle $\phi$ in the sense of travel. Keep also an independently calibrated clock. The three normalized measures are

$$
dP=\frac{dE}{2\pi},\qquad dG=\frac{d\phi}{2\pi},\qquad dU=\frac{dt}{T}.
\qquad (215.10)
$$

Use the positive ratio $j=b/a=\sqrt{1-e^2}$, $0\leq e<1$. This is the magnitude of the signed reading in 209. Put $w=1-e\cos E$. In the frame of perihelion the focus reading of Theorem 209.1 gives

$$
x=a(\cos E-e),\qquad y=aj\sin E,\qquad R=aw.
\qquad (215.11)
$$

The same determinant $xy'-yx'=a^2jw$, with the prime in $E$, measures two changes. Divide by $R^2$ to read the change of angle. Divide by two to read the change of area. Thus

$$
dG=\frac{j}{w}\,dP,\qquad
\frac{d\mathcal A}{\pi ab}=w\,dP.
\qquad (215.12)
$$

I have yet to say how long any part of the orbit takes. Write $dU=h\,dP$, where $h$ is positive and continuous with $\int h\,dP=1$. On each interval put $p_i=P_i$ and $u_i=U_i$. Equation (215.6) has the limiting reading

$$
dG^*=\beta\left(\frac{dP}{dU}\right)^2 dU
=\frac{\beta}{h}\,dP,\qquad
\beta=\left(\int h^{-1}\,dP\right)^{-1}.
\qquad (215.13)
$$

Indeed $P_i/U_i$ is the mean of $1/h$ in interval $i$ with respect to $U$. Uniform continuity makes these means converge uniformly to the density as the largest interval shrinks.

**Theorem 215.4 (The clock selected by agreement).** For the specified marked ellipse, $G^*=G$ exactly when equal fractions of the clock accompany equal fractions of swept area. In that case

$$
\boxed{\displaystyle \beta=j=\frac{\mathcal A_{\mathrm{orb}}}{\pi a^2},\qquad
\dot{\mathcal A}=\frac{\pi a^2}{T}\,\beta.}
\qquad (215.14)
$$

**Proof.** Equality of (215.12) and (215.13) gives $h=(\beta/j)w$. Both $h$ and $w$ integrate to one under $P$. Hence $\beta=j$ and $h=w$. Conversely $h=w$ gives (215.13) with $\beta=j$ since $j/w$ already integrates to one. $\square$

Kepler III supplies a further comparison. At common $\mu=4\pi^2a^3/T^2$ the area rate is $\tfrac12\sqrt{\mu a}\,\beta$. The count supplies the factor that varies with form at fixed $a$.

The marked ellipse, the product comparison and the identification of agreement with focus angle are the premises that select this clock.

## 215.6. Which way did I approach four fifths?

Suppose I resolve one cell into two, keeping its phase labels and clock marks. In (215.6) the denominator changes by

$$
\frac{p_1^2}{u_1}+\frac{p_2^2}{u_2}
-\frac{(p_1+p_2)^2}{u_1+u_2}
=\frac{(p_1u_2-p_2u_1)^2}{u_1u_2(u_1+u_2)}.
\qquad (215.15)
$$

The effective fraction cannot increase. It stays fixed exactly for equal phase densities in the two pieces. Yet my four readings gave $32/41$, **less** than $4/5$. How could refinement ever give me the answer?

**Theorem 215.5 (Intervals and samples).** For the clock of Theorem 215.4 let $\Pi$ partition the orbit into intervals of positive width. Keep the integrated shares $P_i,U_i,G_i$. Then

$$
\beta_\Pi=\left(\sum_i P_i^2/U_i\right)^{-1}\geq j,\qquad
\widehat\beta_\Pi=\left(\sum_i\sqrt{U_iG_i}\right)^2\geq j.
\qquad (215.16)
$$

Both decrease weakly under refinement and tend to $j$ as the mesh tends to zero. Instead, sample $w$ at $m\geq2$ equally spaced phases beginning at perihelion. With $t=e/(1+j)$ the point comparison gives

$$
\boxed{\displaystyle \beta_m^{\mathrm{pt}}
=\left[\frac1m\sum_{k=0}^{m-1}\frac{1}{w(2\pi k/m)}\right]^{-1}
=j\,\frac{1-t^m}{1+t^m}.}
\qquad (215.17)
$$

**Proof.** Cauchy–Schwarz on each interval gives $P_i^2/U_i\leq\int_i w^{-1}dP$ and $\sqrt{U_iG_i}\geq\sqrt j\,P_i$. Sum. Equation (215.15) and $\sum\sqrt{U_iG_i}\leq\sqrt{\sum U_i\sum G_i}$ on each group prove monotonicity. Continuity gives the two limits.

The sampled $w$ has mean one. Give the $m$ places equal phase shares $1/m$ and clock shares $w(2\pi k/m)/m$. Substitution in (215.6) gives the reciprocal mean in (215.17). Use $e=2t/(1+t^2)$ and $j=(1-t^2)/(1+t^2)$. Summing the two conjugate geometric series gives

$$
\frac{j}{w(E)}=\frac{1-t^2}{1-2t\cos E+t^2}
=1+2\sum_{\ell\geq1}t^\ell\cos(\ell E).
\qquad (215.18)
$$

Since $t<1$, average term by term. The mean of $\cos(2\pi k\ell/m)$ over $k$ vanishes unless $m$ divides $\ell$, when it is one. This follows by summing the geometric progression with ratio $\exp(2\pi i\ell/m)$. The surviving terms sum to $(1+t^m)/(1-t^m)$. Invert. $\square$

At $e=3/5$, $t=1/3$. The four samples give $(4/5)(80/82)=32/41$. **I sampled the clock at four places. I never counted the clock between them.** Shifting every sample by half a sample interval multiplies the surviving term of order $rm$ by $(-1)^r$, replacing $t^m$ by $-t^m$ in (215.17). That list approaches the same limit from above.

## 215.7. Can I exchange the ends of the ellipse?

Keep the focus and every geometric mark fixed. Give one orbit the clock $h_-=1-e\cos E$. Give a second traversal $h_+=1+e\cos E$. I have exchanged the time weights half a turn apart.

At the four places the comparison is exact. I have divided the agreement counts of §215.1 by eighty.

| Clock | Marks at successive places | Agreements in the same order | $\beta_4$ |
|:---|:---:|:---:|---:|
| First | $4,10,16,10$ | $20,8,5,8$ | $32/41$ |
| Exchanged | $16,10,4,10$ | $5,8,20,8$ | $32/41$ |

In the limit both clocks give $\beta=j$. The two integrals in (215.13) are related by a translation. For $e=3/5$, the focus angle swept **per unit of eccentric phase** at closest approach is four times that at farthest approach. The exchanged clock predicts one quarter.

**Proposition 215.6 (The misplaced agreements).** The fraction of the predicted angular distribution that must be reassigned to reproduce the focus reading is

$$
\frac12\int\left|\frac{j}{1-e\cos E}-\frac{j}{1+e\cos E}\right|dP
=\frac{2}{\pi}\arcsin e.
\qquad (215.19)
$$

**Proof.** Integrate the positive difference on $-\pi/2<E<\pi/2$. With $z=\sin E$ the integral is $(je/\pi)\int_{-1}^1 dz/(j^2+e^2 z^2)$. This is $2\arctan(e/j)/\pi$. The circle gives zero. $\square$

For each clock divide one period into $M$ equal intervals beginning at the near end. Use the actual phase increment of each interval in (215.7). Compare its predicted share with the angle between its two endpoint rays. The last two columns give half the sum of the absolute differences for $e=3/5$.

| $M$ | $\beta_\Pi$ for either clock | First clock | Exchanged clock |
|---:|---:|---:|---:|
| 4 | 0.901052 | 0.021895 | 0.345335 |
| 16 | 0.808192 | 0.002905 | 0.401440 |
| 64 | 0.800478 | 0.000234 | 0.409495 |
| 256 | 0.800030 | 0.000014 | 0.409638 |

For even $M$ one phase list is a cyclic shift of the other. The totals agree at every resolution in the table. The discrepancies approach zero and $0.409666$ respectively.

I used integrated phase shares. If I keep just $K$ distinct phase labels while indefinitely refining the clock, eventually each occupied cell has one label. Equation (215.7) then gives $K/M$, which tends to zero. **What I retain while refining the comparison matters.**

## 215.8. How much of the orbit can I cover?

Take away the ellipse. Take away the auxiliary circle. Give me a clock and the changing direction from the focus in the orbital plane through one positive turn. I know when each direction was occupied. I have measured no distance.

Put $u=t/T$ and write $dG=g(u)\,du$. Assume $g$ is continuous, positive and of integral one. Apply (215.8) to the two readings that remain. First compare the whole turn,

$$
I=\int_0^1\sqrt{g(u)}\,du,\qquad \widehat\beta=I^2.
\qquad (215.20)
$$

The recovered phase and the clock weight per unit of that phase are

$$
E_*(u)=\frac{2\pi}{I}\int_0^u\sqrt{g(v)}\,dv,\qquad
w_*(u)=\frac{I}{\sqrt{g(u)}}.
\qquad (215.21)
$$

**Theorem 215.7 (Area before radius).** The direction record is realizable by a Kepler ellipse with equal-area timing exactly when there is one constant $\delta$ for which

$$
w_*(u)=1-\sqrt{1-\widehat\beta^2}\cos(E_*(u)-\delta)
\quad\text{throughout the turn}.
\qquad (215.22)
$$

When this holds,

$$
\boxed{\displaystyle
\frac{\mathcal A_{\mathrm{orb}}}{\pi a^2}=\frac ba=\widehat\beta,\qquad
\frac{R(u)}{a}=\sqrt{\frac{\widehat\beta}{g(u)}}.}
\qquad (215.23)
$$

**Proof.** On the ellipse $dU=w\,dP$ and $dG=(j/w)dP$. Thus $\sqrt g\,du=\sqrt j\,dP$ and $I=\sqrt j$. Equations (215.21) recover the geometric phase up to its origin and $w=R/a$.

Conversely $0<I\leq1$ by Cauchy–Schwarz. Write $dP_*=dE_*/(2\pi)$. By construction $dU/dP_*=w_*$ and $dG/dP_*=\widehat\beta/w_*$. Under (215.22) these are precisely the clock and focus densities of (215.12) with eccentricity $\sqrt{1-\widehat\beta^2}$. Orient the ellipse to match the first direction. Integration recovers the entire record. At $\widehat\beta=1$ the direction advances uniformly and the phase origin is arbitrary. $\square$

I have compared the area of the whole orbit with that of its auxiliary circle. The ratio supplies the normalization of every relative radius, just as the finite comparison did in (215.9a). I still need a physical ruler or an independent calibration of $\mu$ together with $T$ to read a length. A line of sight from a moving station would first require a separate reconstruction of the direction at the focus.

## 215.9. Did I recover the two contributions?

Before changing an orbit I can change the question I ask of it. Pair clock readings in equal *phase* intervals. Now the phase is the reference. On the same Kepler ellipse I obtain $1/\int w^2\,dP=1/(1+e^2/2)$. At $e=3/5$ this is $50/59$. Only after specifying which readings must agree can I give the area in (215.14).

Give me $\widehat\beta=4/5$. In the original comparison I would propose $e=3/5$ and relative turning radii $2/5$ and $8/5$. Can I have all three numbers right and still fail to recover an ellipse?

Put $w_2=1-e\cos(2E)$ for $0<e<1$. Assign $dU=w_2\,dP$ and $dG=j\,dP/w_2$. Each half of the turn repeats the same distribution. Both measures have integral one and (215.20) gives $\widehat\beta=j$. Equation (215.21) recovers $w_2$, with exactly the two extreme values just given when $e=3/5$. It reaches each extreme twice in one turn. No change of origin can make it satisfy (215.22).

Now keep the full comparison of Theorem 215.4. I want to read the two shares in [Addendum 209, §10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md#L281-L313). Can I first make that comparison with integer counts?

**Theorem 215.8 (Two shares).** Give $M$ equal clock cells the counts $k_i$, with $K=\sum k_i>0$ and $Q=\sum k_i^2$. For each ordered pair of cells keep both lists with their origins marked. In a second comparison match as many entries as possible and keep only the excess. Pair each resulting list with a copy of itself. The two totals and their shares are

$$
L_\pm=\sum_{i,j}(k_i\pm k_j)^2,\qquad
s_\pm=\frac{L_\pm}{L_++L_-}=\frac{1\pm\beta}{2}.
\qquad (215.24)
$$

**Proof.** The two list lengths are $k_i+k_j$ and $|k_i-k_j|$. Expansion gives $L_\pm=2MQ\pm2K^2$. By (215.7), $\beta=K^2/(MQ)$. $\square$

Take the forty marks of §215.1 as the equal cells. The shares are $73/82$ and $9/82$. In the Kepler limit they are $9/10$ and $1/10$. More generally, keeping positive traversal,

$$
s_+\longrightarrow |A|^2=\frac{1+j}{2},\qquad
s_-\longrightarrow |B|^2=\frac{1-j}{2},\qquad
2|A||B|=e.
\qquad (215.25)
$$

These are the squared magnitudes of the two marks in (209.19). Reversing the orientation exchanges the directed assignments. The unordered magnitudes supply neither phase. Even the two-excursion example above gives the same limiting magnitudes.

I have recovered two contributions to **one orbital form**. Have I thereby measured the two sides of a turbine? Both counts were made on the orbital side.

## 215.10. What changes between perihelia?

Mercury can return to perihelion after the direction from the Sun has advanced by more than one turn. I shall normalize the clock and the unwrapped azimuth on the **same radial return**. I no longer identify one turn of azimuth with that return.

Keep the physical assumptions of [Addendum 210, §§5–8](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-210-what-closes-at-perihelion.md) and [Addendum 212, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-212-mercury-between-perihelia.md). The occupied shell area is $4\pi R^2$. In the static spherical representation, let $N$ be the supported clock rate relative to the distant clock and $H\,dR$ a proper radial step. The circular clock and the completion calibration give

$$
m=\mu_G/c^2,\qquad N^2=1-2m/R,\qquad C=NH=f/f_\infty.
\qquad (215.26)
$$

Here $f$ is the fraction of available labels compatible with completion at a shell as in [Addendum 208, §§15–16](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md). The last identification is a physical premise.

Label the two turning radii by $a(1\mp e)$, with $0<e<1$. Set $p=a(1-e^2)$, $x=m/p$, $0<x\leq1/16$ and $q=e\cos\chi$. Define two radial marks by $R=p/(1+q)=a(1-e\cos E)$ on the corresponding outward and inward branches. Put $j=\sqrt{1-e^2}$. Here $E$ labels radial passage. I have assumed no closed ellipse. For this geodesic comparison, with $K_0>0$ constant on the orbit,

$$
S_p(R)=\sqrt{1-4m/p-2m/R},\quad
\frac{d\phi}{d\chi}=\frac{C}{S_p},\quad
\frac{dt_\infty}{d\phi}=\frac{K_0}{(1+q)^2N^2}.
\qquad (215.27)
$$

**Theorem 215.9 (The common radial mark).** Normalize $dt_\infty$ and $d\phi$ separately to give $dU$ and $dG$ on this return. Write $dP=dE/(2\pi)$ and $dP_*=Z_p\,dP$ for the inverse (215.8) applied to their densities. Then

$$
\boxed{\displaystyle Z_p=\frac{H/S_p}{\int(H/S_p)\,dP},\qquad
\frac{f(R_1)}{f(R_2)}
=\frac{N(R_1)S_p(R_1)Z_p(R_1)}{N(R_2)S_p(R_2)Z_p(R_2)}.}
\qquad (215.28)
$$

**Proof.** Differentiating the two radial readings gives $dE/d\chi=j/(1+q)$, with the limiting values at the turns. Thus

$$
\sqrt{\frac{dt_\infty}{dE}\frac{d\phi}{dE}}
=\frac{\sqrt{K_0}}{j}\frac{H}{S_p}.
\qquad (215.29)
$$

Normalization cancels the common constants. Use $f/f_\infty=NH$ at both shells. $\square$

Dividing time by angle in (215.27) had cancelled $C$. Keeping their correspondences to the same radial mark retains a relative reading of it. With the absolute azimuth available, $C=S_p\,d\phi/d\chi$ already supplies that information.

## 215.11. Can two orbits keep the same comparison?

For the Kepler ellipse the inverse recovered uniform eccentric phase. Suppose I demand the same answer on two orbits with a common radial calibration $H(R)$.

**Theorem 215.10 (Two common shells).** In (215.26)–(215.28), take $m>0$, two distinct $p$ values and two distinct radii common to both passages. The two recovered phases cannot both be uniform in their respective $E$ coordinates. The corrected profiles $S_pZ_p$ must be proportional on the overlap.

**Proof.** Uniformity requires $H/S_p$ to be constant on each orbit. The table of $S_p(R)^2$ would then have a row factor and a column factor. Order the two $p$ values and the two radii increasingly. Equation (215.27) gives the table

$$
\begin{pmatrix} A&A+b\\ A+c&A+b+c\end{pmatrix},
\qquad b,c>0.
\qquad (215.30)
$$

But $(A+b)(A+c)-A(A+b+c)=bc>0$, whereas a product table has equal cross-products. For the last assertion multiply the first equation of (215.28) by $S_p$. Only the normalization of $H$ depends on the orbit. $\square$

For one Mercury comparison keep $p$ fixed. Use the three profiles in (212.4),

$$
C_\lambda=1+\lambda x(q-q^3)S_p,\qquad \lambda=-1,0,1.
\qquad (215.31)
$$

The change in $d\phi/d\chi$ is odd under passage to the opposite radial mark. Its integral over a return vanishes. Let $Z_+$ and $Z_-$ be the limiting values at perihelion and aphelion. For the nominal elements and constants of (210.29) [4], $e=0.20563593$ and $x\simeq2.662482056\times10^{-8}$.

| $\lambda$ | Azimuth per radial return | $10^9(Z_+-Z_-)/(Z_++Z_-)$ |
|---:|:---:|---:|
| $-1$ | Same | 5.707 |
| $0$ | Same | 10.950 |
| $1$ | Same | 16.194 |

To reproduce the last column substitute $q=\pm e$ in $C_\lambda/(NS_p)$. The common normalization cancels. To first order the contrast is $xe[2+\lambda(1-e^2)]+O(x^2)$.

These are calculated differences between three proposed calibrations. A station records a signal return. The propagation and adjustment comparisons of 212 remain necessary to ask how much of the difference a station can distinguish. I have made no new fit to the ranging data.

## 215.12. How many of these orbits count as One?

Return to [Part III, §§8.16–19](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-iii.md#L3955-L4024). Let $N_{\mathrm{orb}}$ count ordinary orbital closures and $N_{\chi_G}$ the enclosing occurrences in the same comparison domain. The constraint law reads

$$
\Delta A_{\mathrm{orb}} N_{\mathrm{orb}}
=C_G\lambda_G N_{\chi_G},\qquad
C_G=C_G^{\mathrm{out}}+C_G^\Phi.
\qquad (215.32)
$$

The residual closure asymmetry $\Delta A_{\mathrm{orb}}$ and the swept area $\mathcal A_{\mathrm{orb}}$ answer different questions. The constraint $C_G$ here also differs from the relative completion fraction $C$ in (215.26).

Give me every ordinary mark, including the phase of each observation. Give me in addition the positive total in (215.32) at the end of two orbits. Can I tell you how many enclosing occurrences there were?

**Theorem 215.11 (A return lost by the ordinary reading).** Allow a second mark with two values at each ordinary place. At the end of each lap either keep it or reverse it. In this comparison count an enclosing occurrence each time the ordinary starting place and the initial mark return together. Allow the contribution per occurrence to depend on the continuation rule. No function of the ordinary history, the number of laps and the terminal weighted total recovers the enclosing count for both rules on every positive even window.

**Proof.** Start the second mark at zero. After $n$ laps its two readings are $0$ and $n\bmod 2$. At the end of $2k$ laps, $k>0$, choose $v>0$ and form the following two records.

| Reading | Keep | Reverse |
|:---|---:|---:|
| Ordinary returns | $2k$ | $2k$ |
| Joint returns | $2k$ | $k$ |
| Contribution per joint return | $v$ | $2v$ |
| Terminal total | $2kv$ | $2kv$ |

All ordinary observations agree by construction. The same inputs would have to give two different counts. $\square$

Retain the second mark after the first lap and the two answers separate. Fix the contribution independently at one positive value and the total also suffices. An intermediate total after the first lap would distinguish this pair of records.

In [Theorem 209.10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md#L314-L342) I supplied the continuous double cover. With direction fixed, one turn then *must* reverse both fine marks. The choice in the table has already been made by that requirement. Whether the return of those marks is the particular occurrence $\chi_G$ is a further physical question.

## 215.13. What can one orbit tell me about another?

Suppose two orbital closures have independently been shown to be equivalent representatives of the same enclosing transition class. In [Part I, §3.9.4](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L2018-L2041) that equivalence allows me to replace one representative with the other while keeping the right side of (215.32) fixed.

**Proposition 215.12 (A conditional comparison of residuals).** For positive residuals, common steady comparison time and a common Kepler calibration, the equivalence just specified gives

$$
\boxed{\displaystyle
\frac{\Delta A_2}{\Delta A_1}=\frac{T_2}{T_1}
=\left(\frac{a_2}{a_1}\right)^{3/2}.}
\qquad (215.33)
$$

**Proof.** Equate the weighted residuals. Use complete counts in a common interval of whole periods or their steady rates $1/T_i$. Kepler III gives the last equality. $\square$

Give the second orbit four times the semimajor axis and the same eccentricity. I have sixteen times the swept area and eight times the residual per return under this hypothesis. One fixed conversion of swept area into residual fails. A common central parameter alone gives me no license to make the replacement.

Now let the Moon return to perigee. I can ask whether the line of apsides has returned to the same direction. I can also ask whether a particular place on Earth has returned to the same alignment with the Moon. These comparisons need not close together.

Suppose an additional direction advances by $s/t$ of a turn per radial return, with $s,t$ coprime positive integers. The first joint return requires $t$ radial returns, since $ks/t$ is an integer first at $k=t$. An irrational advance has no exact finite joint return. A physical comparison must specify its resolving power. This example assigns no fixed ratio to the Moon.

At active isometric stall $F=F_0$ and $V=0$. Both sides of (215.2) vanish. ATP turnover can continue. Even in muscle, measuring both sides of Hill’s equation leaves open how the supply of ATP is maintained.

**What would it mean to read the gravitational equivalent of ATP regeneration?** Give one muscle preparation a finite supply of ATP. In a second, replace the ATP as it is used. I can observe the same number of working transitions and even the same ATP use over a finite interval. To distinguish those preparations I must also read replacement of the supply.

An alignment can recur while the relative rotation and the lunar orbit change. Counting the alignments does not tell me how much of the capacity expended in that change is restored. That comparison would require an independently identified contribution to the same capacity over the same interval.

## 215.14. Which of us counted the ellipse?

You read four and sixteen as the two turning distances. Their sum gave you twice $a$. Their difference gave you twice $ae$. You obtained $e=3/5$ and $b/a=4/5$ from the proposed ellipse.

I read four and sixteen as the numbers of marks at two of four specified places. I obtained $32/41$. I could have given you that answer before saying what those places measured. The marked area comparison of 209 is what allowed the two counts to be read together.

As I sampled more of the intervening places, the effective fraction approached four fifths. When I exchanged the time weights at opposite places, the fraction still approached four fifths. You had to ask **where the agreements occurred** to distinguish the clocks.

I then covered every distance. With the clock and the directions still in view, I recovered the normalized area. It supplied the common reference for every relative radius. Even then I had to keep the whole turn to tell whether I had counted one excursion from the near end to the far end and back, or two.

In muscle I could read the force and velocity of the enclosing shortening separately from the displacement and recurrence in the working body. Kepler’s equal-area law gives the orbital counterpart of the latter reading. The count that entered the proposed shortening-heat comparison also reads the form of the orbit. Neither the partition of the enclosing gravitational constraint nor its renewal follows from that count alone.

In Addendum 213 I asked which changes a muscle could sustain while remaining one muscle.

Consider a muscle that shortens. Its molecular switches repeatedly return. With each return, the muscle can become shorter. The recurrence of the subordinate ones is compatible with a change in the enclosing One.

Now consider the Moon. It repeatedly returns to perigee while its orbit recedes from Earth.

In both comparisons I can read the form of the subordinate closure. In muscle I can also read the enclosing change realized through those closures.

**When the molecular switches return, the muscle shortens. When the Moon returns, what is the enclosing gravitational change being realized?**

### Sources

1. A. V. Hill, [The heat of shortening and the dynamic constants of muscle](https://doi.org/10.1098/rspb.1938.0050), *Proceedings of the Royal Society B* **126** (1938), 136–195.
2. J. E. Baker and D. D. Thomas, [A thermodynamic muscle model and a chemical basis for A. V. Hill’s muscle equation](https://doi.org/10.1023/A:1005615925390), *Journal of Muscle Research and Cell Motility* **21** (2000), 335–344.
3. J. E. Baker, [Thermodynamics and kinetics of a binary mechanical system](https://doi.org/10.1021/acs.langmuir.2c01622), *Langmuir* **38** (2022), 15905–15916.
4. Jet Propulsion Laboratory, [Approximate positions of the planets, Table 1](https://ssd.jpl.nasa.gov/planets/approx_pos.html) and [Astrodynamic parameters](https://ssd.jpl.nasa.gov/astro_par.html). The numerical inputs are specified in (210.29).

### Formal verification

Lean checks the finite pairing and refinement identities, the integer inverse and its uniqueness, reciprocal clock comparisons, complementary shares, the two-shell obstruction in cleared counts, the return counterexample and the conditional comparison of representatives. The limiting measures, angular reconstruction, series and orbital calibrations are developed in the text. Numerical checks use constructed records and nominal elements.

