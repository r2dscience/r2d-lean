---
r2d_id: "addendum-208"
title: "R²D Addendum 208 — Multiplicity Before Gravitational Area"
subtitle: "When does the shell count also measure gravitational support?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 208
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

**I counted twenty-six ways to occupy one shell. I covered the label on that shell and left the rest of the record in view. I could put back only thirteen of the twenty-six. Which count measures gravitational area?**

## 208.1. What happened to the other thirteen?

Give me four places. In each place I can write either of two signs. Count the plus signs and subtract two. The five readings $-2,-1,0,1,2$ have multiplicities $1,4,6,4,1$.

Make the comparison three times in distinguishable roles. I have given you no lengths, directions in space or center of attraction. I have given you three numbers. Multiply their multiplicities.

Keep a triple when its product exceeds $6^2\cdot1$ and is at most $6^2\cdot4$. A reading of either $2$ or $-2$ puts the product at or below the lower threshold. Three zeros put it above the upper threshold. Here is everything that remains.

| Nonzero entries | Choice of places | Choice of signs | Product | Triples |
|:---|---:|---:|---:|---:|
| One | 3 | 2 | 144 | 6 |
| Two | 3 | 4 | 96 | 12 |
| Three | 1 | 8 | 64 | 8 |

Reverse all three signs. Every triple has a different partner. The twenty-six labels fall into thirteen pairs.

Keep the member whose first nonzero entry is positive. I have $9+3+1=13$ choices. A different surrounding record can require the opposite sign. Across both records I still have all twenty-six labels.

In [Addendum 207](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md) I asked which readings belonged to one occurrence. Here I keep those readings together and ask **how many ways can I complete that occurrence?**

I will now construct two catalogs and show where the difference enters a measurement of gravitational support.

## 208.2. What does one more mark admit?

In [Part I, §3.5.3](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html) I wrote $K=e^P=\Theta/W$. Before I can evaluate the mean compatible enclosing multiplicity I must say what counts once in the denominator.

Use the symmetric comparison of [Addendum 198, §§1–3](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html). Give each of three independently assignable roles $2m$ binary places. Write $k$ for the excess of the number of plus signs over $m$. The deficit measures the logarithmic loss of multiplicity from the central reading.

$$
B_m(k)=\binom{2m}{m+k},\quad q_m(k)=\ln\frac{B_m(0)}{B_m(k)},\quad
Q_m(\mathbf k)=\sum_{a=1}^3 q_m(k_a).
\qquad (208.1)
$$

The receiver distinguishes the ordered marks $0,\ldots,m$ of a single comparison. It retains the greatest mark whose deficit the joint reading reaches. For $0\le j<m$ the entire fiber of that mark is

$$
D_{m,j}=\{\mathbf k\in\{-m,\ldots,m\}^3:q_m(j)\le Q_m(\mathbf k)<q_m(j+1)\}.
\qquad (208.2)
$$

**Theorem 208.1 (The native shell).** Every such mark occurs in the image. Write $F_m(j)$ for the count strictly below $q_m(j)$ and $K_m(j)=|D_{m,j}|$. For $0\le L<U\le m$,

$$
K^{\rm shell}_{m,[L,U)}=
\frac{\sum_{j=L}^{U-1}K_m(j)}{U-L}
=\frac{F_m(U)-F_m(L)}{U-L}.
\qquad (208.3)
$$

**Proof.** Successive binomial coefficients have ratio $(m-j)/(m+j+1)<1$. Thus $(j,0,0)$ belongs to its own layer. The layers are disjoint and exhaust exactly the difference of the two strict sublevel sets. There are $U-L$ receiving marks. $\square$

Equivalently, the product of the three multiplicities exceeds $B_m(0)^2B_m(j+1)$ and is at most $B_m(0)^2B_m(j)$. This gives the opening count with $m=2$, $j=1$.

Each admitted triple counts once. Its multiplicity has already served to determine its admission. Counting all the words it replaces would restore the very distinction I just relinquished.

## 208.3. Why count the marks in one order?

The same numerator gives different answers to three familiar questions. Increase the deficit by one unit. Increase the ordered comparison by one unit. Increase the count of signed labels by one unit. Which of the three did I do?

Let $s>0$ be the limiting deficit. In the units of [Addendum 199, §§3–5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html), the one-sided, two-role and three-role counts are

$$
C_1^+(s)=\sqrt{s},\qquad C_2(s)=\pi s,\qquad
C_3(s)=\frac{4\pi}{3}s\sqrt{s}.
\qquad (208.4)
$$

In these limits one index step has unit $1/\sqrt m$. The counts of one, two and three roles carry the first, second and third powers of that unit. Thus a three-role count per one-role mark has unit $1/m$, the unit of a two-role count.

The ordered count takes each mark once. The two signs give the same deficit. Direct differentiation gives

$$
\frac{dC_3}{ds}=2\pi\sqrt{s},\qquad
\frac{dC_3}{dC_1^+}=4\pi s=4C_2,\qquad
\frac{dC_3}{d(2C_1^+)}=2\pi s.
\qquad (208.5)
$$

**Theorem 208.2 (The ordered reference).** Let $T$ be continuous on $[0,\infty)$, differentiable with positive derivative on $(0,\infty)$, with $T(0)=0$ and $T(1)=1$. Require the increment $E=C_3'/T'$ to be additive under every split of positive deficit. Then $T(s)=\sqrt{s}$ and $E(s)=4\pi s$. Conversely this reference satisfies the requirement.

**Proof.** Extend $E$ by zero at zero. Positivity and additivity give monotonicity. Integer subdivision gives $E(r)=ar$ for positive rationals, where $a=E(1)$. Squeeze each real argument between rationals. Then $T'(s)=2\pi/(a\sqrt{s})$. The derivative of $T(u^2)$ is $4\pi/a$ for $u>0$. Continuity at zero and the unit mark give $a=4\pi$. Equation (208.5) proves the converse. $\square$

For example, a deficit of five can be reassigned as two and three. The shell increment per ordered mark gives $20\pi=8\pi+12\pi$. The increment per unit deficit fails this comparison because $\sqrt5\ne\sqrt2+\sqrt3$.

The enclosure specifies the redistribution that must preserve the count. That requirement selects the reference. I still have to establish that one step of the finite count yields the derivative in (208.5).

## 208.4. Can I take the difference before the limit?

Suppose I know a cumulative count to leading order in $j^3$. An error proportional to $(-1)^j j^2$ disappears on division by $j^3$. Take the difference between neighbors and the error has the same order as the shell I want to measure.

I need closer control of the threshold. Write $S_d(t)$ for the number of integer $d$-tuples whose sum of squares is at most $t$. Set $S_d(t)=0$ for negative $t$.

**Theorem 208.3 (A bounded displacement).** Let $m>0$, $2j\le m$, $j^2\le Dm$, $D>0$. Put $b=D/2+4D^2$ and $d=4b+1$. Then

$$
S_3(j^2-d)\ \le\ F_m(j)\ \le\ S_3(j^2+d).
\qquad (208.6)
$$

**Proof.** The exact increment of the deficit is

$$
q_m(r+1)-q_m(r)=\ln(1+(r+1)/m)-\ln(1-r/m).
\qquad (208.7)
$$

For $|t|\le1/2$, the logarithmic series gives $|\ln(1-t)+t+t^2/2|\le2|t|^3$. In (208.7) the first two terms after multiplication by $m$ are $2r+1$ and $-(2r+1)/(2m)$. Sum from $r=0$ to $k-1$ for $0\le k\le j$.

$$
\left|m q_m(k)-k^2+\frac{k^2}{2m}\right|
\le\frac{4kj^3}{m^2},\qquad |m q_m(k)-k^2|\le b.
\qquad (208.8)
$$

Symmetry covers negative $k$. A triple strictly below the threshold has every $|k_a|<j$. The inner ball also has this property. Allow $b$ for each of the three readings and another $b$ for the threshold. The extra unit in $d$ keeps the inner comparison strict. This proves both inclusions. $\square$

The sum of squares entered as a bound on the discrepancy between two counts. This is why I kept the second term of each logarithm. Bounding the two quadratic contributions separately would let the error grow with $j$. Their difference leaves the bounded quantity in (208.8). I have measured every displacement in the indices of a binomial table.

## 208.5. How thin can the shell be?

**Theorem 208.4 (Every positive width).** Let $L=L_m<U=U_m$ eventually, with $L/\sqrt m\to x>0$ and $U/\sqrt m\to y\ge x$. Then

$$
\lim_{m\to\infty}\frac{K^{\rm shell}_{m,[L,U)}}{m}
=\frac{4\pi}{3}(x^2+xy+y^2).
\qquad (208.9)
$$

In particular, for $j/\sqrt m\to x>0$,

$$
q_m(j)\longrightarrow x^2,\qquad
\frac{K_m(j)}{m}\longrightarrow 4\pi x^2.
\qquad (208.10)
$$

**Proof.** The lattice estimate needed here, with $t$ the squared radius, is

$$
S_3(t)=v\,t\sqrt t+o(t),\qquad v=4\pi/3.
\qquad (208.11)
$$

[D. R. Heath-Brown, *Lattice Points in the Sphere*, p. 1](https://ora.ox.ac.uk/objects/uuid%3A4b17126d-c3a0-4827-8fa2-0ad82872d17e/files/me7f34dbccd8f722360ff3e424379cec9#page=1) gives the stronger error $O_\varepsilon(R^{21/16+\varepsilon})$ at radius $R=\sqrt t$. Choose $\varepsilon<11/16$ positive.

For $j/\sqrt m\to x>0$, take $D>x^2$. Eventually $j^2\le Dm$ and $2j\le m$. Equation (208.8) gives the deficit limit. The two bounded shifts of $j^2$ in (208.6) change the leading term of (208.11) by $O(j)$. Thus $F_m(j)=v j^3+o(m)$.

Apply this estimate at both ends of the band. Divide the difference by $m(U-L)$. The error tends to zero even when $U-L=1$. The leading term is $v(U^2+UL+L^2)/m$. Take the limit. For $L=j$ and $U=j+1$, both ends have limit $x$. $\square$

The distinction is between resolving a single mark and occupying it once. At higher resolution the one mark admits a growing number of triples. I can count them all before the first occurrence.

A band of limiting width $h=y-x$ gives $4\pi(x^2+xh+h^2/3)$. Every shrinking width gives the same $4\pi x^2$. One native mark suffices. That mark admits the whole interval between two successive deficits. Counting triples at exact equality would discard part of the fiber.

## 208.6. Why does a quarter reappear?

Cover the third role. Which pairs have at least one completion at or below the deficit of mark $j$? The third reading can be zero. Every nonzero third reading costs additional deficit. The projected count is therefore

$$
N_m(j)=\big|\{(a,b)\in\{-m,\ldots,m\}^2:q_m(a)+q_m(b)\le q_m(j)\}\big|.
\qquad (208.12)
$$

Here the threshold itself counts. This projection concerns the entire admitted domain through $j$. For $m=2$ and $j=1$, the origin and four axial pairs qualify. The four pairs $(\pm1,\pm1)$ each give $4\cdot4<6\cdot4$ and fail. I have five projected labels and twenty-six shell labels. The factor of four is a relation between limits.

**Theorem 208.5 (The quarter in a common reference).** At each projected label give the receiver one elementary peak comparison against the adjacent reference. Require all combinations of these assignments, coverage of every assignment by the enclosing domain and replacement of its continuations by the assignment itself, as in [Addendum 202, §§4–5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.html). For $j/\sqrt m\to x>0$,

$$
\frac{W_m^{\rm rec}}{W_m^{\rm ref}}
=\left(\frac{B_m(0)}{B_m(1)}\right)^{N_m(j)}
=(1+1/m)^{N_m(j)},
\qquad (208.13)
$$

$$
\frac{K_m(j)}{4m}-\ln\frac{W_m^{\rm rec}}{W_m^{\rm ref}}
\longrightarrow 0.
\qquad (208.14)
$$

**Proof.** The receiving rule permits multiplication in (208.13). The two-coordinate version of (208.6) bounds $N_m(j)$ between $S_2(j^2-d)$ and $S_2(j^2+d)$. Center a unit square on each lattice point of the disk of radius $\sqrt t$. The union contains the disk of radius $\sqrt t-\sqrt2/2$ for large $t$ and lies inside the disk of radius $\sqrt t+\sqrt2/2$. Thus $S_2(t)/t\to\pi$ and $N_m(j)/m\to\pi x^2$. Since $m\ln(1+1/m)\to1$, both terms in (208.14) tend to $\pi x^2$. $\square$

I take the logarithm of the ratio of two receiving multiplicities. Taking the logarithm of the shell count would give $P^{\rm shell}$, a different reading.

## 208.7. When does the count acquire an area unit?

Take $j=\sqrt m$ at square values of $m$. The third column counts the triples I can admit at one mark. The last two columns compare that count in its native unit with four times the logarithm in (208.13). I used the integer admission tests before evaluating the logarithm.

| $m$ | $j$ | $K_m(j)$ | $K_m(j)/m$ | $4N_m(j)\ln(1+1/m)$ |
|---:|---:|---:|---:|---:|
| 256 | 16 | 3,402 | 13.28906 | 12.42887 |
| 1,024 | 32 | 13,490 | 13.17383 | 12.52904 |
| 4,096 | 64 | 51,734 | 12.63037 | 12.55023 |
| 16,384 | 128 | 208,298 | 12.71350 | 12.55650 |
| 65,536 | 256 | 826,910 | 12.61765 | 12.56466 |

The two limits are $4\pi$. The individual shell count can move away from that value as I increase the resolution. Theorem 208.4 allows these reversals.

**The gravitational reading.** Give one scaled comparison unit the length $\ell_B$ of the common background. In the spherical reading of [Addendum 41, §§3–8](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-041-gravitational-area-occurs-before-areal-radius.html), the unit of one finite shell distinction is $\ell_B^2/m$. I obtain the area and then the areal radius.

$$
\mathcal A_G=\ell_B^2\lim_{m\to\infty}\frac{K_m(j)}m
=4\pi\ell_B^2 x^2,\qquad
r_A=\sqrt{\frac{\mathcal A_G}{4\pi}}=\ell_B x.
\qquad (208.15)
$$

**Two shells.** At common resolution take $j/\sqrt m\to x>0$ and $k/\sqrt m\to y>0$. Divide (208.10) for the two shells. The unknown area unit cancels. With $P_m^{\rm shell}(j)=\ln K_m(j)$,

$$
P_m^{\rm shell}(k)-P_m^{\rm shell}(j)
\longrightarrow \ln\frac{\mathcal A_2}{\mathcal A_1}
=2\ln\frac yx.
$$

At the horizon, the further common Planck calibration of [Addendum 200](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-200-what-does-the-gravitational-horizon-count.html) and (202.20) gives the relative logarithmic reading $\Delta\mathcal A_H/(4\ell_P^2)$. The background supplies the ruler. See [Addendum 163, §4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.html).

In [Addendum 206](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html) I put $\pi$ before geometry. Here the multiplicity comparison precedes the first occupied shell. Repeated occupancy creates the geometry we read. The sphere is our geometric representation of that reading. The area swept out in one orbital comparison and the enclosing area of (208.15) remain distinct.

## 208.8. What must I keep while replacing one label?

Take a finite nonempty family of shells. Let $X_i$ be the $n_i$ labels of shell $i$. Give the enclosure a nonempty domain $\Omega\subseteq\prod_i X_i$ that covers every individual label. Cover the label at $i$. Let $R_i$ be the set of distinct remaining records. Several complete records can leave the same remainder.

I now use $W$ and $\Theta$ at this receiving boundary. The denominator in $e^{P^{\rm cut}_i}$ counts retained surrounding records. The denominator in $e^{P^{\rm shell}}$ counted ordered marks. Write $d_i(r)$ for the number of ways to complete $r\in R_i$.

$$
W_i=|R_i|,\qquad
\Theta=|\Omega|=\sum_{r\in R_i}d_i(r),\qquad
K_i^{\rm cut}=\frac{\Theta}{W_i}=f_i n_i,\quad
f_i=\frac{\Theta}{W_i n_i}.
\qquad (208.16)
$$

The fraction $f_i$ is the mean fraction of labels still available. Count each retained record once. Weighting it by the frequency with which it occurs would change the question.

**Theorem 208.6 (One area calibration).** A single positive multiplier converts the completion counts $K_i^{\rm cut}$ to the available counts $n_i$ at every shell exactly when all $f_i$ agree. Equality in the same units at every shell holds exactly when $\Omega=\prod_i X_i$.

**Proof.** Splitting off coordinate $i$ injects $\Omega$ into $R_i\times X_i$. Hence $0<f_i\le1$. The required multiplier at $i$ is $1/f_i$. Equality $f_i=1$ makes the injection onto. I can replace that coordinate by every one of its labels while retaining all the others. If I can do this at every coordinate, start with any admitted record and substitute one coordinate at a time to reach any prescribed tuple. The full product plainly suffices. $\square$

**A mean need not be a possible answer.** Admit the three pairs $(0,0),(0,1),(1,0)$. Cover either coordinate. The retained zero admits two completions and the retained one admits one. I have $K^{\rm cut}=3/2$, although no record has a fractional number of completions. At both cuts the fraction is $3/4$ and the conversion to the available count is $4/3$.

Under the replacement rule of [Addendum 204](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html), further ways to realize the same retained tuple disappear from this count when every tuple in the stated domain has a continuation and the receiver retains exactly its tuple identity.

## 208.9. Which count remains constant across shells?

Mark the two ends of an ordered comparison $0$ and $L$. Between them are $L$ gaps. Each interior mark points to a neighbor. Require every chain of pointers to reach an end. A right pointer followed by a left pointer would trap the chain between two neighbors. Thus the left pointers precede the right pointers. There is exactly one unused gap $i$. Every choice of that gap works.

Place one shell label at each gap. Keep the gap tag $i$ and the record on all the used gaps. Each such partial record counts once. Which end receives mark $j$? The outer end receives it exactly when $i<j$.

**Theorem 208.7 (The common comparison).** Write $U_j$ for the fraction of tagged records that assign mark $j$ to the outer end. Then

$$
Z=\sum_{i=0}^{L-1} W_i,\qquad U_j=\frac{\sum_{i<j}W_i}{Z},
\qquad \Delta U_i=U_{i+1}-U_i=\frac{W_i}{Z},
\qquad (208.17)
$$

$$
K_i^{\rm cut}\Delta U_i=\frac{\Theta}{Z},\qquad
n_i\Delta U_i=\frac{\Theta}{Z f_i}.
\qquad (208.18)
$$

**Proof.** The tag makes the sets of retained records disjoint. Exactly the $W_i$ records tagged $i$ change endpoint between marks $i$ and $i+1$. This gives (208.17), $U_0=0$ and $U_L=1$. Multiply by (208.16). $\square$

**Three gaps.** Give them two, three and six labels with all combinations admissible. There are $36$ complete records. Cover the first gap and I retain $18$ records. Cover the second and I retain $12$. Cover the third and I retain $6$. The three steps are $1/2$, $1/3$ and $1/6$. Each label count times its step is one.

If instead I count the completed records with a gap tag and retain all the ways to fill the gap, each tag occurs $\Theta$ times. That procedure gives identical steps $1/L$ everywhere. I would have counted the completions before asking how many of them went with one retained record.

The first identity of (208.18) survives every restriction of the joint domain that leaves it nonempty. The second tells me exactly what I must check before I use the area of §208.7 in its place.

## 208.10. Can I detect the restriction three shells at a time?

Take six positive marks, each with its own layer (208.2). Every label $u$ has a different partner $-u$. For a pair $u,v$, take the sign of $\sum_a u_a v_a$. If the sum vanishes, take the sign of the product of their first nonzero entries. Call this comparison $\sigma(u,v)$. Reversing either label always reverses the sign, including at a tie.

Let $\sigma_{ij}$ compare the labels at gaps $i$ and $j$, numbered here from one. Give the two catalogs the following admission rules.

$$
A:\ \sigma_{12}\sigma_{34}\sigma_{56}=+1,\qquad
B:\ \sigma_{12}\sigma_{56}=+1.
\qquad (208.19)
$$

**Theorem 208.8 (Six shells).** The catalogs agree on the count of every specification of up to three labels. A single area calibration works in $A$ and fails in $B$.

**Proof.** Fix any three or fewer labels. In each catalog at least one unconstrained label still enters the sign test. Reversing it pairs each completion of the unrestricted product with another of opposite sign. Exactly half survive in either catalog.

Now cover just one label. When it enters the test, every surrounding record admits one member of each opposite pair. When it is absent from the test, every retained record admits all its labels. This gives the two rows below. Apply Theorem 208.6. $\square$

| Catalog | $f_1$ | $f_2$ | $f_3$ | $f_4$ | $f_5$ | $f_6$ |
|:---|---:|---:|---:|---:|---:|---:|
| $A$ | 1/2 | 1/2 | 1/2 | 1/2 | 1/2 | 1/2 |
| $B$ | 1/2 | 1/2 | 1 | 1 | 1/2 | 1/2 |

Give each gap the twenty-six labels of §208.1. Each catalog contains $26^6/2=154{,}457{,}888$ records. In $A$ every gap admits thirteen replacements and every step is $1/6$. In $B$ the middle two gaps admit twenty-six and their steps are $1/10$. Each of the other four admits thirteen and its step is $1/5$.

**The other thirteen remain available on the shell. What I held fixed determined whether I could use them.**

## 208.11. Can I test the identification by doubling one count?

First compare records at the same limiting deficit $s=x^2$. If their limiting fractions disagree, a single function of $s$ already fails. Suppose the fractions converge to a common value $f(s)$ at each $s$. Theorem 208.4 and (208.16) then give the count that survives retention of the surrounding record.

$$
E(s)=\lim_{m\to\infty}\frac{K^{\rm cut}_m}{m}=4\pi s f(s),\quad
D(s)=E(2s)-2E(s)=8\pi s[f(2s)-f(s)].
\qquad (208.20)
$$

The available area always doubles with the deficit in this limit. Does the completion count double with it?

**Theorem 208.9 (Doubling).** Take a positive range closed under doubling. Suppose $f(s)\to f_\infty>0$ at large $s$. Then $D(s)=0$ throughout the range exactly when $E(s)=4\pi f_\infty s$ throughout the range.

**Proof.** Divide (208.20) by $8\pi s$ and add the successive differences.

$$
\sum_{k=0}^{n-1}\frac{D(2^k s)}{8\pi\,2^k s}
=f(2^n s)-f(s).
\qquad (208.21)
$$

If all differences vanish, take $n\to\infty$. The converse follows by substitution. $\square$

**Why specify a limiting fraction?** The positive fraction

$$
f(s)=\frac{3+\cos(2\pi\log_2 s)}4
\qquad (208.22)
$$

passes every doubling comparison. It takes the value one at $s=1$ and one half at $s=\sqrt2$. Successive doublings keep those two values apart indefinitely.

Full additivity over all positive splits would itself give proportionality by the rational subdivision argument of §208.3. It is the **completion count** that must pass that test here. Additivity of the available count leaves the entire difference between the two catalogs in §208.10 undetected.

## 208.12. How accurately must the count double?

An exact identification across all thresholds is stronger than agreement through the first correction at large radius. I can test the latter without solving for an orbit.

Take the resolution limit of §208.11 first. Now increase $s$ in a common calibration. Write $a$ for a signed coefficient.

**Theorem 208.10 (The first correction).** If $f(s)\to f_\infty$ as $s\to\infty$, then

$$
\lim_{s\to\infty}\frac{D(s)}{\sqrt s}=4\pi(\sqrt2-2)a
\quad\Longleftrightarrow\quad
\lim_{s\to\infty}\sqrt s\,[f(s)-f_\infty]=a.
\qquad (208.23)
$$

**Proof.** A term $a/\sqrt{s}$ in $f$ contributes $4\pi a\sqrt{s}$ to $E$. Taking its doubled difference gives the stated coefficient. Put $g(s)=f(s)-f_\infty-a/\sqrt{s}$. The remaining comparison reduces to

$$
\sqrt s\,[g(2s)-g(s)]\longrightarrow0
\quad\Longleftrightarrow\quad
\sqrt s\,g(s)\longrightarrow0.
\qquad (208.24)
$$

The right side implies the left directly. Conversely take $\varepsilon>0$. For all sufficiently large $u$, the absolute difference $|g(2u)-g(u)|$ is at most $(1-1/\sqrt2)\varepsilon/\sqrt u$. Begin at any such $s$ and sum along $s,2s,4s,\ldots$. The geometric series gives $\varepsilon/\sqrt s$. Since $g(2^n s)\to0$, this bounds $|g(s)|$. $\square$

For $f(s)=1-1/(s+2)$ the completion count more than doubles at every positive $s$. Yet $D(s)=o(\sqrt s)$. It passes the zero-coefficient test while failing exact doubling.

By (208.15), $1/\sqrt s=\ell_B/r_A$. I can therefore read the sign and size of the first inverse-radius term directly from the difference between two completion counts.

For example, take $f(s)=1-b/\sqrt s$ on $s>b^2$ with $b>0$. The fraction approaches one. Dividing $D$ by the entire area would send the answer to zero. Dividing by $\sqrt{s}$ gives $4\pi(2-\sqrt2)b$. Agreement on the leading area leaves that entire coefficient undetermined.

This is the order of interest in comparing successive returns of Mercury. Before assigning a correction to an orbit I must determine which clock and which length accompany the count.

## 208.13. Does a common turn fix a common clock?

Mark two recurrences with the same $M$ cyclic labels. Read the delay $b-a$ modulo $M$. Give every complete record and every tagged partial record the same independent pair of marks. Keep both marks when a shell label is covered.

**Theorem 208.11 (A part of a turn).** A specified set of $h$ delays admits $Mh$ pairs. If I count completions in that part of the turn against all retained pairs, the comparison is

$$
K_i^{\rm part}\Delta U_i
=\frac{\Theta Mh}{W_i M^2}\Delta U_i
=\frac hM\frac{\Theta}{Z}.
\qquad (208.25)
$$

**Proof.** Choose the first mark and the delay. They determine the second mark uniquely. In the full turn both complete and partial counts acquire the same factor $M^2$. Restricting the numerator to the chosen delays gives (208.25). $\square$

With eight marks there are sixty-four pairs. Each of the eight possible delays occurs eight times. Keeping four delays leaves thirty-two pairs. A half turn gives half the total in either catalog of §208.10. Its fraction tells me nothing about how many completions constitute a full turn. I specified the two independent marks when I made this comparison. Their independent replacement is a separate question.

**Theorem 208.12 (Counting ticks).** Give the two endpoints $b_0$ and $b_L$ distinct tick records in one shared interval. At mark $j$ retain a tagged partial record and one tick of the endpoint to which it leads. The number of these records per retained partial record is

$$
b_j=\frac{b_0\sum_{i\ge j}W_i+b_L\sum_{i<j}W_i}{Z}
=(1-U_j)b_0+U_j b_L.
\qquad (208.26)
$$

**Proof.** Partition the records according to their omitted gap. Each admits all the ticks of just one endpoint. The two sums in (208.26) exhaust the $Z$ choices of partial record. $\square$

I have counted the ways to retain a tick. To identify this comparison with the rate of an occupied clock, I need a test of how that clock combines occurrences.

## 208.14. What if I exchange the clocks?

Take two independent comparisons. Set the two endpoint rates of the first to $x,y$ in a common unit. Give the second the same rates in reverse order. Make their tick streams distinguishable. Pooling the streams first gives the rate $x+y$ at both ends.

Let a strictly increasing coordinate $F$ on positive rates admit a positive half-comparison $M(x,y)$ for every pair.

$$
F(M(x,y))=\frac{F(x)+F(y)}2.
\qquad (208.27)
$$

**Theorem 208.13 (Exchange of the endpoints).** Combining the two half-comparisons gives the same rate as pooling the two streams first for every $x,y>0$ exactly when $F$ is increasing affine.

$$
M(x,y)+M(y,x)=x+y
\quad\Longleftrightarrow\quad
F(t)=\alpha t+\beta,\quad \alpha>0
\qquad (208.28)
$$

Here each side asserts the corresponding identity over its entire positive domain.

**Proof.** Strict increase and (208.27) give symmetry. Exchange then forces $M(x,y)=(x+y)/2$. Consequently pairs with the same sum have the same sum of $F$ values.

Compare $(1+u,1+v)$ with $(1,1+u+v)$. The function $G(u)=F(1+u)-F(1)$ is additive and increasing on the nonnegative axis. Rational subdivision gives $G(u)=\alpha u$ with $\alpha>0$. For any $x>0$, compare $(x,2)$ with $(1+x,1)$. This extends the same affine expression to every positive rate. Conversely an increasing affine $F$ gives the arithmetic mean. $\square$

**A clock that fails.** Take $F(t)=t^2$. Each half-comparison reads $\sqrt{(x^2+y^2)/2}$. For unequal rates their sum exceeds $x+y$, since the difference of the squared totals is $(x-y)^2$.

A clock may compare successive rates by ratios. The exchange test asks a further physical question. Can I pool two distinguishable streams of ticks before or after making the comparison and read the same total?

## 208.15. Which area measures gravitational support?

Let $N$ be the rate of a static clock relative to a common reference. Take a positive proper step $\Delta\ell_i$ across each gap. In the static comparison of [Addendum 158, §9](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html) and [Addendum 199, §6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html), read the change of specific work in the common clock unit as $c^2\Delta N_i$. Multiply its value per proper step by the area.

**Theorem 208.14 (Gravitational calibration).** For $c>0$ the total support $J_i$ has the same value across the comparison exactly when the product of the last three factors below is constant.

$$
J_i=c^2\mathcal A_i\frac{\Delta N_i}{\Delta\ell_i}
=c^2\frac{\Theta}{Z}
\left(\frac{\mathcal A_i}{K_i^{\rm cut}}\right)
\left(\frac{\Delta N_i}{\Delta U_i}\right)
\frac{1}{\Delta\ell_i}.
\qquad (208.29)
$$

**Proof.** Substitute (208.18). The common factor $c^2\Theta/Z$ is positive. Cancel it between any two gaps. $\square$

**Corollary 208.14.1.** Give every available shell label the same area unit, use equal proper steps and take a common positive clock increment per unit of $U$. Then $J_i$ is constant exactly when $f_i$ is constant.

**Proof.** Write $\mathcal A_i=p n_i$, $\Delta N_i=b\Delta U_i$ and $\Delta\ell_i=l$. Equation (208.29) becomes $J_i=c^2 p b\Theta/(l Z f_i)$. $\square$

The same algebra gives $f_i\mathcal A_i\Delta N_i/\Delta\ell_i=c^{-2}f_iJ_i$ independent of $i$. In a refinement with a common finite limit of these constants and converging difference quotients, $f\mathcal A\,dN/d\ell$ is constant. A common $f$ gives the inverse-area reading. Variation in one calibration can compensate for variation in another. Measuring only their product cannot separate them.

**Twenty-six or thirteen?** Twenty-six counts the available labels. Thirteen counts the compatible replacements in the first catalog. Twice that number recovers the available count at every shell there.

In the second catalog apply the same clock and ruler tests. Compare the support at a middle gap with the support at an end gap. The areas agree. The clock steps are in the ratio $(1/10)/(1/5)=1/2$. I read half as much support at the middle gap.

The enclosing relation decides what I can replace while keeping the rest of the occurrence. This is the comparison I would lose by measuring each shell separately.

## 208.16. What did Kepler leave for the shell to settle?

Write $R=r_A$ and $d\ell=H\,dR$. Compare positive $N,H$ in the static spherical reading of [Addendum 158, §9](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html). The exact circular recurrence law with the clock normalized at infinity gives $N^2=1-2m_g/R$, where $m_g=\mu_G/c^2>0$. Differentiate that relation.

$$
R^2 N\frac{dN}{dR}=m_g,\qquad
R^2\frac{dN}{d\ell}=\frac{m_g}{NH}.
\qquad (208.30)
$$

The first comparison holds for every choice of $H$. Even the ratio of proper shell volume to proper thickness gives $4\pi R^2 H/H=4\pi R^2$ for every such choice. Where will I read the remaining distinction?

**Theorem 208.15 (The remaining comparison).** Retain the smooth calibrated comparison of §208.15. Suppose $N,H\to1$ and $f\to f_\infty>0$ at infinity. Then

$$
NH=\frac{f(s)}{f_\infty},\qquad s=\frac{R^2}{\ell_B^2}.
\qquad (208.31)
$$

On a positive range closed under doubling, $NH=1$ throughout the range exactly when $E(2s)=2E(s)$ throughout the range.

**Proof.** By §208.15, $f R^2 dN/d\ell$ is constant. Equation (208.30) makes this constant $f m_g/(NH)$. Its value at infinity is $f_\infty m_g$. Cancel $m_g$ and apply Theorem 208.9. $\square$

A constant fraction gives $H=1/N$. The alternative fraction $f=N$ gives $H=1$. These two readings of (208.31) share every circular clock and every spherical area. To choose between them I must establish what survives when I retain the surrounding record.

**Multiplicity precedes gravitational area. What the enclosure retains determines which multiplicity the area measures.**

### Formal verification

The Lean project checks the finite shells, band limits, quarter comparison, six-shell catalogs, redistribution and clock tests. The sphere estimate (208.11) and the disk limit enter as explicit hypotheses where used. The static calculation starts with the circular derivative and the calibrated support relation. The physical identifications and the smooth passage appear in the text.
