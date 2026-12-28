---
r2d_id: "addendum-223"
title: "R²D Addendum 223 — What Is Duration?"
subtitle: "The correspondence retained by a calibrated clock"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 223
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

An enclosing multiplicity can preserve the initial and final occurrences of a passage while losing the number of calibrated recurrences realized between them. This distinction is established for a finite succession of uniform comparisons in one spatial direction. A reciprocal change of reference preserves the product of two opposed increments. The balanced reading of this product gives the duration of one uniform segment. Accumulation along the passage requires the correspondence of the increments within each segment.

A finite count of agreements realizes the accumulated duration. An independent construction recovers the same quantity from the area under a family of comparison curves. Finitely many readings give sharp bounds on a specified range. The results determine which distinctions must survive recursive replacement if both the endpoint comparison and the elapsed reading are to remain available.

## 223.1. The recurrence counted by a clock

In [Addendum 214, §§4–5](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-214-what-must-occur-together.md#L78-L102), eight changes count once at the boundary of a complete return. A numbering of the eight changes establishes their order. The duration of the return requires a further correspondence.

**Definition 223.1 (Calibrated passage).** Let an enclosing comparison identify a representative closure, successive occurrences of that closure and the cuts delimiting a passage. A uniform calibration assigns the same positive duration $u$ to each representative closure. Between like phases separated by $n$ complete closures the elapsed reading is $un$.

Unmatched endpoint phases require an additional reading. Where the calibration varies, each count must be converted in the interval to which its calibration applies. The distinction between a count and its physical assignment is developed in [Part IV, §3.18](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/canon/part-iv.md#L2117-L2133) and [Addendum 58, §§16–20](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-058-physical-clock-calibration-occurs-before-the-hubble-rate.md#L518-L574).

Three changes can occur in the description of the passage. Relabelling a clock changes the numbers assigned to its successive marks. A change of inertial reference changes the coordinate time assigned to the passage. Replacement at a receiving boundary determines which distinctions among passages remain readable there. Each change has a separate condition of preservation.

**Proposition 223.1 (Uniform relabelling).** A function $f\colon\mathbb Z\to\mathbb R$ assigns equal increments to every translate of each interval precisely when

$$
f(n)=f(0)+kn.
\qquad (223.1)
$$

Preservation of strict order requires $k>0$.

**Proof.** Translation of the unit interval gives $f(n+1)-f(n)=k$ for every integer $n$. Successive addition in both directions gives (223.1). Conversely the difference of any two values in (223.1) depends only on the difference of the arguments. $\square$

Uniform increments on all translates of two consecutive positive lengths suffice. Subtraction of the shorter interval from the longer at a common initial mark leaves a unit interval at every possible final mark. One longer interval alone can fail. The increasing readings $2n$ and $2n+(n\bmod 2)$ agree at every even mark and both advance four units over any two steps. From an even mark the divisions of those four units are $2+2$ and $3+1$.

## 223.2. The area of a uniform comparison

The order condition of [Addendum 197, §12](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-197-what-counts-as-one-event.md#L356-L380) permits multiplication of two positive comparison weights by the same constant. This preserves every ranking and changes the product by the square of that constant. A comparison of products therefore requires a common calibration.

Adopt the uniform comparison in one direction of [Addendum 35, §10](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.md#L372-L405). Let $p=Z_+$ and $q=Z_-$ be the positive opposed increments of one segment. In the reciprocal family of [Addendum 163, §§5–6](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.md#L165-L244), a reference $r>0$ assigns the pair $(p/r,rq)$. In terms of the relative weights of Addendum 197, $r$ is the square root of the weight ratio. Define

$$
T(r)=\frac{p/r+rq}{2},\qquad X(r)=\frac{rq-p/r}{2}.
\qquad (223.2)
$$

The enclosing product is given before its expression in coordinate readings. This is the order of area before radius in the present comparison. The area counts the product of opposed increments. Its expression in (223.2) and its balanced reading are

$$
\mathcal A=pq=T(r)^2-X(r)^2,\qquad d=\sqrt{\mathcal A}.
\qquad (223.3)
$$

Every positive pair with product $\mathcal A$ occurs at some $r$. In particular,

$$
T(r)-d=\frac{(\sqrt p-r\sqrt q)^2}{2r}.
\qquad (223.4)
$$

Thus the least coordinate time occurs at the unique balance $c=\sqrt{p/q}$, where the two increments are equal and $X(c)=0$.

**Theorem 223.1 (Duration of a uniform segment).** Let a nonnegative real reading on positive real pairs be invariant under every reciprocal change and additive on contiguous segments of common ratio $p/q$. Its value is $u\sqrt{pq}$ for a constant $u\ge0$.

**Proof.** At balance every pair is represented by $(d,d)$. Write $g(d)$ for the reading there. Additivity at ratio one gives $g(d+e)=g(d)+g(e)$ for positive $d,e$. Nonnegativity implies monotonicity. Subdivision gives $g(m/n)=mg(1)/n$ for positive integers $m,n$. Bounding a positive real number by rationals approaching it from below and above gives $g(d)=dg(1)$. Conversely along a common ratio the pairs are positive multiples of one pair. The square root of the product is homogeneous of degree one and adds on this family. $\square$

A calibrated unit fixes $u=g(1)>0$. In the physical units of [Addendum 35, §18](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.md#L614-L650), $u=1/a_\Phi$ and the interval reads $\mathrm d\tau^2=\mathrm dt^2-\mathrm dx^2/c_\Phi^2$. Theorem 223.1 assumes the full reciprocal comparison. The conditions under which whole counts suffice to determine this reading are considered in [Addendum 224](../../Addendum224/text/addendum-224-what-makes-a-return-a-clock.md).

## 223.3. The endpoint interval and the elapsed reading

**Definition 223.2 (Passage).** Let $H$ be a nonempty finite succession of uniform segments of one clock. Let $(p_i,q_i)$ be their opposed increments in a common reference and calibration. Write $d_i=\sqrt{p_iq_i}$, $c_i=\sqrt{p_i/q_i}$ and

$$
P=\sum_i p_i,\quad Q=\sum_i q_i,\quad
T_H(r)=\frac{P/r+rQ}{2}.
\qquad (223.5)
$$

The enclosing comparison specifies which increments belong to the same segment. The elapsed reading in calibrated count units is $D=\sum_i d_i$. The balanced reading of the endpoints is $E=\sqrt{PQ}$.

**Theorem 223.2 (Accumulation).** For every such passage,

$$
\begin{aligned}
D&=\sum_i\min_{r>0} T_i(r)\\
 &\le\min_{r>0}\sum_i T_i(r)=E.
\end{aligned}
\qquad (223.6)
$$

Equality holds precisely when all segments have the same balancing reference.

**Proof.** At the common balance $\sqrt{P/Q}$ the sum of the left sides of (223.4) is $E-D$. Each summand is nonnegative and vanishes exactly at the balance of its segment. A common balance of all segments also balances the totals. $\square$

Consider two passages with a common initial occurrence.

| Passage | First pair | Second pair | $(P,Q)$ | $D$ |
|:---|:---|:---|:---|:---|
| A | $(4,4)$ | $(1,1)$ | $(5,5)$ | $4+1=5$ |
| B | $(4,1)$ | $(1,4)$ | $(5,5)$ | $2+2=4$ |

At $r=1$ the first clock remains at one spatial mark. The second has signed displacements $-3/2$ and $3/2$, each in coordinate time $5/2$. The clocks arrive at the same final occurrence. Their elapsed readings differ by one calibrated unit. This is a finite realization of the dependence of proper time on the path [1].

Two different positive settings determine $P,Q$ since $2rT_H(r)=P+r^2Q$. Even the entire family of endpoint readings agrees for A and B.

**Theorem 223.3 (Endpoint obstruction).** Let $F$ be a real function of a positive endpoint pair, additive under every concatenation and invariant under the reciprocal change of factor two. Then $F$ vanishes identically.

**Proof.** Applying the change to $(4p,q)$ and then to $(2p,2q)$ gives equal readings on $(4p,q)$, $(2p,2q)$ and $(p,4q)$. Addition of the first and last pairs gives $F(5p,5q)=2F(2p,2q)=4F(p,q)$. Five repetitions of the original pair give $5F(p,q)$ for the same reading. Hence $F(p,q)=0$. $\square$

## 223.4. The finite agreement count

Let the enclosing One admit two profiles of positive whole counts $a_i,b_i$ under common segment labels. Count ordered pairs of alternatives agreeing in their label, as in [Addendum 219, §§1–2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-219-what-does-the-magic-angle-count.md#L30-L90). Taking both alternatives from the first profile gives $p_i=a_i^2$. Taking both from the second gives $q_i=b_i^2$. Taking the first alternative from one profile and the second from the other gives $a_ib_i$. Consequently,

$$
P=\sum_i a_i^2,\qquad Q=\sum_i b_i^2,\qquad D=\sum_i a_i b_i.
\qquad (223.7)
$$

Here the elapsed reading is itself a count of the agreements admitted across the two profiles. Passage A pairs $(2,1)$ with $(2,1)$. Passage B pairs $(2,1)$ with $(1,2)$. The two separate agreement counts are insensitive to this change of correspondence.

**Theorem 223.4 (Deficit in squared readings).** The difference between the area of the endpoint comparison and the square of the elapsed reading is

$$
PQ-D^2=\sum_{i<j}(a_i b_j-a_j b_i)^2.
\qquad (223.8)
$$

**Proof.** In the expansion of $PQ$ and $D^2$ the terms with matching indices cancel. For each pair of distinct indices the remaining terms are $a_i^2b_j^2+a_j^2b_i^2-2a_i b_j a_j b_i$. Their sum gives (223.8). Substitution of real coordinates $a_i=\sqrt{p_i}$ and $b_i=\sqrt{q_i}$ extends the identity to every passage of Definition 223.2. $\square$

In the inner product representation $D/E=\cos\alpha$, where $\alpha$ compares the two profiles across segments. The cosines for A and B are $1$ and $4/5$. In Addendum 219 the angle compares one contribution with the sum of all contributions. The reference parameter $r$ is independent of both angles.

One additional count suffices when $P,Q$ are retained. Combining the two contributions at each label gives

$$
S=\sum_i(a_i+b_i)^2=P+Q+2D.
\qquad (223.9)
$$

The values of $S$ are $20$ and $18$. If both orientations are available, subtraction gives $S-\sum_i(a_i-b_i)^2=4D$, the comparison of [Addendum 192, §5](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-192-when-do-two-rulers-count-as-one.md#L165-L197). The single count $S$ can retain the consequence of the pairing after its individual entries have been lost.

## 223.5. Change of temporal reference

In the calibrated spatial comparison of [Addendum 222, §222.5](../../Addendum222/text/addendum-222-what-is-depth.md), the position of a matched mark varies with viewpoint at a rate $-fB/Z_i$. The corresponding change of coordinate time for one fixed segment can be calculated directly. Put $s=\ln r$ and write $T_s=T(e^s)$ and $X_s=X(e^s)$.

**Proposition 223.2 (Change of reading).** For a fixed uniform segment,

$$
\frac{\mathrm dT_s}{\mathrm ds}=X_s,\qquad
\frac{\mathrm dX_s}{\mathrm ds}=T_s,\qquad
d^2=T_s^2-\left(\frac{\mathrm dT_s}{\mathrm ds}\right)^2.
\qquad (223.10)
$$

For any $h\ne0$ two time readings determine the signed displacement by

$$
X_s=\frac{T_{s+h}-T_s\cosh h}{\sinh h}.
\qquad (223.11)
$$

**Proof.** Differentiating the two exponentials in (223.2) gives the first two identities. Substitution in (223.3) gives the third. Multiplication of the exponentials by $e^{-h}$ and $e^h$ gives $T_{s+h}=T_s\cosh h+X_s\sinh h$, proving (223.11). $\square$

The sign here follows the shift $(p/r,rq)$. The inverse shift changes the sign of the mixed terms in the transformation of [Addendum 35, §§16–17](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.md#L555-L607). The derivative compares references at a fixed passage.

At settings $1$ and $2$ the first segment of B reads $5/2$ and $2$. With $h=\ln 2$ the hyperbolic cosine and sine are $5/4$ and $3/4$. Equation (223.11) gives $X_0=-3/2$ and (223.10) gives $d=2$. Applying the same calculation to the endpoints of either complete passage gives $E=5$.

Independent changes $(p_i/r_i,r_iq_i)$ preserve every $d_i$ and hence $D$. To add the opposed increments across segments the endpoint comparison requires their conversion to a common reference.

## 223.6. Area under the common reading

Suppose the receiving boundary retains a single sum at each reference. Let each segment contribute the smaller amount common to its two opposed readings. Define

$$
\begin{aligned}
K_H(r)&=\sum_i\min(p_i/r,rq_i)\\
      &=T_H(r)-\sum_i |X_i(r)|.
\end{aligned}
\qquad (223.12)
$$

**Theorem 223.5 (Integral comparison).** The accumulated duration is half the area under the common reading on the logarithmic reference scale,

$$
D=\frac12\int_0^\infty K_H(r)\,\frac{\mathrm dr}{r}.
\qquad (223.13)
$$

**Proof.** Below $c_i$ the smaller entry is $rq_i$. Above $c_i$ it is $p_i/r$. The respective integrals with measure $\mathrm dr/r$ are $q_i c_i$ and $p_i/c_i$. Both equal $d_i$. Addition over the finite set of segments proves (223.13). $\square$

Let $U$ be the sum of the positive signed displacements at a given reference and $V$ the sum of the absolute values of the negative ones. Combining the endpoints before taking the smaller entry gives $K_{\text{end}}(r)=\min(P/r,rQ)$. Its excess over (223.12) is $U+V-|U-V|=2\min(U,V)$. It follows that

$$
E-D=\int_0^\infty\min(U(r),V(r))\,\frac{\mathrm dr}{r}.
\qquad (223.14)
$$

The excess measures the opposed displacements cancelled by the endpoint comparison.

Each summand in $K_H(e^s)$ has the form $d_i\exp(-|s-\ln c_i|)$. At $s=\ln c_i$ its left derivative exceeds its right derivative by $2d_i$. Summands with other balances are differentiable there. Half the change of slope therefore gives the total duration at each distinct balancing reference. These totals also determine the whole curve. Their order of occurrence remains undetermined.

## 223.7. Bounds from finitely many comparisons

Let $0<r_0<\cdots<r_n$, with $n\ge1$, bracket every balance $c_i$. Put $K_j=K_H(r_j)$ and define

$$
\begin{aligned}
w_j&=\frac{r_{j+1}-r_j}{r_{j+1}+r_j},\\
2L&=K_0+K_n+\sum_{j=0}^{n-1} w_j(K_j+K_{j+1}),\\
B&=\max_{0\le j<n}\frac{r_j+r_{j+1}}{2\sqrt{r_jr_{j+1}}}.
\end{aligned}
\qquad (223.15)
$$

**Theorem 223.6 (Finite resolution).** The sampled readings satisfy

$$
L\le D\le BL.
\qquad (223.16)
$$

Equality on the left holds precisely when every balance is sampled.

**Proof.** Consider the contribution $k(r)=d\min(r/c,c/r)$ of one segment balanced in an adjacent interval $[l,h]$. For adjacent settings $x<y\le l$ the product of $(y-x)/(y+x)$ with $k(x)+k(y)$ equals $k(y)-k(x)$ because $k$ is proportional to $r$. For $h\le x<y$ the product is $k(x)-k(y)$ because $k$ is proportional to $1/r$. Summation on each side cancels the two extreme terms of (223.15), leaving the segment contribution

$$
L_c=\frac{h}{h+l}\big(k(l)+k(h)\big)
   =d\,\frac{lh+c^2}{(l+h)c}.
\qquad (223.17)
$$

The identities

$$
\begin{aligned}
(l+h)c-(lh+c^2)&=(c-l)(h-c),\\
lh+c^2-2c\sqrt{lh}&=(\sqrt{lh}-c)^2
\end{aligned}
\qquad (223.18)
$$

give $L_c\le d\le (l+h)L_c/(2\sqrt{lh})$. The first inequality is strict in the interior. Addition gives (223.16) and the stated equality condition. $\square$

The factor for one interval is $\cosh(\tfrac12\ln(h/l))$. Inserting $\sqrt{lh}$ divides the logarithmic interval equally and minimizes the larger of the two new factors. At fixed extremes and fixed $n$ the sum of the logarithmic lengths is fixed. Their maximum is minimized when the lengths are equal.

## 223.8. Sharpness of the finite bound

**Theorem 223.7 (An unresolved interval).** The factor $B$ in (223.16) is attained by the ratio of the durations of two passages agreeing at every sampled setting and in all endpoint comparisons.

**Proof.** Choose an adjacent interval $[l,h]$ attaining the maximum in (223.15). Assign both passages the first profile of opposed increments $(p_1,p_2)=(lh^2,hl^2)$. The second increments and resulting balances are

| Passage | $(q_1,q_2)$ | $(c_1,c_2)$ | $D$ |
|:---|:---|:---|:---|
| I | $(h,l)$ | $(\sqrt{lh},\sqrt{lh})$ | $(l+h)\sqrt{lh}$ |
| II | $(l,h)$ | $(h,l)$ | $2lh$ |

The totals $P,Q$ coincide. For $r\le l$ the common reading of each passage is $rQ$. For $r\ge h$ it is $P/r$. These ranges contain all sampled settings. The ratio of the displayed durations is $(l+h)/(2\sqrt{lh})=B$. $\square$

For A and B of §223.3 the settings $1/2$ and $2$ both give $K_H=5/2$ for each passage. Equation (223.16) gives $4\le D\le5$. The two passages realize the extremes. The additional setting $1$ gives $5$ for A and $2$ for B.

## 223.9. Preservation through replacement

Fix the passages that the enclosing One admits in a common place, a calibration and a common reference for their endpoints. Following [Addendum 141](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-141-background-scales-before-motion.md#L265-L284) and [Addendum 217](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-217-what-must-different-intelligences-agree-upon.md#L57-L84), a record is sufficient for specified tests when all passages identified by the record agree on those tests.

**Theorem 223.8 (Sufficient record).** Two passages agree in endpoint time at every reference and in total duration after every common continuation, including the empty continuation, precisely when they agree in

$$
(P,Q,D).
\qquad (223.19)
$$

**Proof.** Each entry adds under concatenation. Equality of the triples therefore gives equality of all the indicated readings after any common continuation. Conversely, with the empty continuation two distinct endpoint settings recover $P,Q$ by (223.5). The elapsed reading gives $D$. $\square$

The theorem specifies distinctions up to recoding. For the profiles of §223.4, $S$ can replace $D$ in the triple. For elapsed duration alone $D$ suffices. If each block $J$ is replaced by its balanced endpoint reading $\sqrt{P_JQ_J}$, merging blocks can only increase or preserve the resulting sum by Theorem 223.2. The original elapsed reading survives precisely when each block has a common balance among its constituent segments.

Reversing B preserves (223.19) and the entire curve (223.12). At $r=2$ the coordinate times to the intermediate mark are $2$ and $17/4$ in the two orders. The elapsed reading can survive loss of the order of the segments, just as the order of marks in §223.1 can survive loss of their durations.

## 223.10. Conclusion

In muscle the enclosing comparison can admit more molecular switches returning in parallel during the same interval. The aggregate number of molecular returns then increases while the clock reading remains fixed. Conversely, the same initial and final lengths can delimit passages of different durations. [Addendum 58](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-058-physical-clock-calibration-occurs-before-the-hubble-rate.md#L852-L912) distinguishes parallel closure from the coherence required of a clock.

In the spatial comparison the enclosing One determines which marks belong to the same occupied form under a change of viewpoint. In the temporal comparison it determines which recurrences belong successively to the same calibrated passage. Duration measures the accumulated recurrence preserved under the admitted changes of reference. The product of the endpoint counts can survive replacement after the correspondence determining that accumulation has ceased to be readable.

## References

1. T. Jacobson. [Phys410, Classical Mechanics Notes](https://www.physics.umd.edu/grt/taj/410b/410notes.pdf#page=20). University of Maryland, 2012, §§10.1.3–10.1.5.

## Formal verification

The six Lean 4.19.0 modules contain 98 named theorems. The finite comparisons use whole counts or cleared denominators.

| Result | Lean modules |
|:---|:---|
| Uniform integer relabelling, orientation and agreement on longer windows | Calibration |
| Reciprocal product, two-segment comparison and endpoint obstruction | TemporalArea |
| Finite profile agreements, squared deficit and the additional count | Paired |
| Concatenation, sufficient records and loss of order | Carry |
| Common readings, cancellation and polynomial bounds for one interval | Overlap |
| Equal outer readings and unequal durations for whole-count examples | Window |

The real uniqueness argument, differentiation, integration, general sampling bounds, optimal spacing and physical interpretation are supplied in the text.
