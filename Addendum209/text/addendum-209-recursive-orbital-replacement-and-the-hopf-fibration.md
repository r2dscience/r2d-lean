---
r2d_id: "addendum-209"
title: "R²D Addendum 209 — Recursive Orbital Replacement and the Hopf Fibration"
subtitle: "What returns after one orbit?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 209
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

**I asked for two readings. You gave me both. I asked how many possibilities the orbit admitted at that mark. You told me four. I changed the count to sixteen and gave you back exactly the same two readings. What did I change?**

## 209.1. Four or sixteen?

Give each of two recurrences a mark on a four-place clock. Call the marks $u$ and $v$. Count in turns. Ask each clock to report twice its mark, dropping whole turns. Both zero and half a turn report zero.

Now give the four successive places of a receiving clock four, ten, sixteen and ten compatible labels. Begin at the sum of the two original marks. Advance the receiving clock by a quarter turn and count again.

| $u$ | $v$ | Reports $(2u,2v)$ | First count | Next count |
|---:|---:|:---:|---:|---:|
| $0$ | $0$ | $(0,0)$ | 4 | 10 |
| $1/2$ | $0$ | $(0,0)$ | 16 | 10 |
| $0$ | $1/2$ | $(0,0)$ | 16 | 10 |
| $1/2$ | $1/2$ | $(0,0)$ | 4 | 10 |

Advance either clock by half a turn. Four becomes sixteen. Advance both from the first row. Four comes back. Count a complete cycle from any of the four places and I have forty labels.

These are the counts for one Keplerian comparison. At the first mark I read closest approach. On changing one of the two marks I read farthest approach on an ellipse whose perihelion points the other way. Both readings lie on the same ray from the focus.

**What must the enclosing One retain when it replaces the two marks?** It must distinguish the first row from the second. Does it also have to distinguish the first row from the fourth?

## 209.2. Which count did Kepler read?

At a receiving mark $i$ the multiplicity is $W_{n,i}=|\pi_n^{-1}(i)|$. In the opening example $\pi_n$ assigns each of forty labels to its place on the receiving clock. The whole cycle has the same count at every starting place. The count compatible with a specified place changes.

What becomes of that distinction in the continuous reading of a repeated orbit? Fix the size of the comparison. Let $a>0$ be the semimajor axis in the chosen unit, $e$ the eccentricity and $j$ the signed ratio of the minor to the major semiaxis. Thus $e^2+j^2=1$. Begin with $0<e<1$. Let $m$ count eccentric anomaly in turns from perihelion, $d$ the direction of perihelion in turns from a common reference, and $E=2\pi m$.

In the frame turned through $d$, the occupied focus reading of [Addendum 158, §§2–4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html) is

$$
x=a(\cos E-e),\qquad y=aj\sin E.
\qquad (209.1)
$$

In [Addendum 198, §§4–5](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html) each marked phase admits the labels of an auxiliary two-direction comparison. At threshold $s$ their limiting measure is $C_2(s)=\pi s$. The antipodal replacement $z=w^2$ gives $s=|w|^2=|z|$. In common count units I therefore read

$$
L(m)=C_2(s)/\pi=\sqrt{x^2+y^2}=a(1-e\cos E).
\qquad (209.2)
$$

**Theorem 209.1 (The marked area comparison).** With the prime denoting differentiation in $E$, the oriented area and the normalized receiving measure satisfy

$$
xy'-yx'=ajL(m),\qquad
d\mathcal A=\pi ajL(m)\,dm,\qquad d\mu=\frac{L(m)}{a}\,dm.
\qquad (209.3)
$$

**Proof.** Substitute (209.1) and use $\cos^2 E+\sin^2 E=1$ in both the squared distance and the determinant. The oriented area increment is half the determinant times $dE$. The integral of $L$ over one turn is $a$. Thus $d\mathcal A/d\mu=\pi a^2j$. $\square$

At $a=10$, $e=3/5$ the four successive samples of (209.2) give the opening table. Each is a value of the density at a mark. Integrating over the intervening quarter turns would give a different table. Equal steps of eccentric anomaly generally take unequal times.

## 209.3. Which relationship did the two reports lose?

I can compare a change in phase with a change in direction. Count both modulo one. At the positive circular limit the forward reading is $p_+=m+d$. At the negative circular limit the orbit runs the other way and the forward reading is $p_-=m-d$. I will derive these limits from the same occupied reading in §209.8.

Which changes keep one of the reports fixed? Holding $p_-$ fixed permits $(\Delta m,\Delta d)=(u,u)$. Holding $p_+$ fixed permits $(v,-v)$. Use the native turn of each comparison once. Combining them gives

$$
F(u,v)=(m,d)=(u+v,u-v),\qquad
(p_+,p_-)=(2u,2v).
\qquad (209.4)
$$

**Theorem 209.2 (Two consecutive replacements).** Every ordinary marked record $(m,d)$ has precisely two presentations. Every pair of circular reports admits precisely two ordinary marked records.

**Proof.** Given $(m,d)$, choose either solution of $2u=m+d$ and put $v=m-u$. This solves both equations. The second solution adds half a turn to both $u$ and $v$. Write $h=1/2$ and

$$
\tau(u,v)=(u+h,v+h),\qquad
F^{-1}(F(u,v))=\{(u,v),\tau(u,v)\}.
\qquad (209.5)
$$

The same sum and difference applied to $(m,d)$ give the circular reports. Applying the result a second time gives the alternatives $(m,d)$ and $(m+h,d+h)$. $\square$

The choice between the first and second rows of the table concerns **relative alignment**. Changing only $u$ or only $v$ selects the other marked orbit. The choice between the first and fourth rows concerns **common reversal**. Both present the same marked orbit.

In recursive replacement the two presentations in (209.5) count once as a marked closure. Replace once more by the pair of circular reports and two marked closures now count once. Can the second replacement sustain the first count in our table?

It cannot. Both steps replace two with one, but only the second loses the distinction between four and sixteen.

## 209.4. Why read a quarter turn later?

At $m=1/4$ the first reading is ten. The alternative $m+h$ also gives ten. A quarter turn later the two readings are sixteen and four. Can I choose a delay that works wherever I begin?

**Theorem 209.3 (The sharp two-reading test).** Let $t$ be a delay in turns of eccentric anomaly. Compare the two alternatives of §209.3 at the starting mark and again after $t$. Write $G_t(m)$ for the squared separation of the two pairs of counts. Then

$$
\begin{aligned}
G_t(m)&=[L(m)-L(m+h)]^2+[L(m+t)-L(m+t+h)]^2\\
&=4a^2e^2[1+\cos(2\pi t)\cos(4\pi m+2\pi t)].
\end{aligned}
\qquad (209.6)
$$

Consequently

$$
\min_m G_t(m)=4a^2e^2(1-|\cos(2\pi t)|).
\qquad (209.7)
$$

The largest guaranteed separation occurs exactly at $t=1/4$ and $3/4$ modulo one.

**Proof.** A half turn reverses the cosine. Square the two differences and add. The identity for the sum of two squared cosines gives (209.6). As $m$ varies, the last cosine attains both signs of unity. This gives (209.7). The maximum of the minimum requires the first cosine to vanish. $\square$

For the opening numbers a quarter turn gives $G=144$ at every starting mark. This is a separation of twelve in the two readings taken together. At the circular limit it vanishes.

**Corollary 209.3.1.** For $e>0$, the two circular reports together with these quarter-turn samples recover exactly $(m,d)$.

**Proof.** The reports leave two alternatives. Equation (209.7) separates them. Both samples and both reports are fixed by $(m,d)$, so every comparison just made still identifies $(u,v)$ with $\tau(u,v)$. $\square$

A quarter turn maximizes the margin for this count test. The delay is measured on the anomaly clock. The receiving measure in (209.3) determines the corresponding fraction of the period.

## 209.5. How many answers survive on a finite clock?

Give each contribution $2K$ places, $K\ge1$. Represent one whole turn by $2K$ units. Permit every ordered pair. All sums and differences in this paragraph are taken modulo $2K$.

**Theorem 209.4 (The three counts).** Under the two successive replacements in (209.4), the numbers of distinguishable answers are

| Question | Number of answers | Original pairs per answer |
|:---|---:|---:|
| Which two doubled marks? | $K^2$ | 4 |
| Which ordinary marked closure? | $2K^2$ | 2 |
| Which two primitive marks? | $4K^2$ | 1 |

**Proof.** A doubled mark has $K$ values and two preimages. The two separate reports therefore identify four original pairs. Equal sums and differences require the two changes to agree and twice either change to vanish. The only changes are $(0,0)$ and $(K,K)$. Each ordinary class has two members. Divide the original count by the corresponding class sizes. $\square$

At $K=2$ there are sixteen pairs, eight ordinary marked closures and four pairs of separate reports. In [Theorem 204.1](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html) take the complete answers to be the ordinary marked closures. The number $D$ of missing report pairs is zero. The excess $E$ of complete answers over occupied report pairs is $K^2$. Every pair occurs. Each occurs twice.

**Which grid?** Start instead with $K$ places each for the ordinary phase and direction. Its points in $2K$ units are $(2m,2d)$. Their two lifts are

$$
(m+d,m-d),\qquad (m+d+K,m-d+K)\pmod {2K}.
\qquad (209.8)
$$

These are precisely the pairs of equal parity. Both expressions have that property. Conversely a pair of equal parity has even sum and even difference. This restricted grid has $2K^2$ inputs. On an odd clock doubling is invertible, so the two replacements are bijective there. A clock must resolve a half turn to compare the two presentations.

## 209.6. May I reset a mark that I can advance?

On the ordinary marked record the two changes act by

$$
U_t(m,d)=(m+t,d+t),\qquad V_t(m,d)=(m+t,d-t).
\qquad (209.9)
$$

They commute. Holding the other contribution fixed, every different advance gives a different answer. On the continuum every marked record can be reached from every other one.

**Theorem 209.5 (Advancing and replacing).** The two actions have exactly two changes in common, the identity and $U_h=V_h$. A prescribed change of the first contribution alone,

$$
[u,v]\longmapsto [f(u),v],\qquad [u,v]=\{(u,v),(u+h,v+h)\},
\qquad (209.10)
$$

gives a well-defined operation on the ordinary records exactly when

$$
f(u+h)=f(u)+h\qquad\text{for every }u.
\qquad (209.11)
$$

**Proof.** If $U_s$ and $V_t$ give the same result, the first coordinate requires $s=t$ and the second requires $s=-t$. Thus $t$ is zero or $h$. For (209.10), start with either presentation of one record. The second output entries differ by $h$. The first entries must therefore differ by $h$ as well. This is precisely (209.11). $\square$

Every translation $f(u)=u+t$ passes. Setting $f(u)=c$ for an independently supplied $c$ fails. A rule that extracts only the first change would have to preserve $U_h$ and erase $V_h$. I would be asking it to give two answers to the same input.

This is the distinction of [Addendum 204, §§3–6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html) in orbital form. Here the obstruction follows directly from the intersection of the two changes. The additive count assumptions used for other comparisons in that addendum are unnecessary.

**I can advance either contribution while preserving the whole relationship. Can I take it away and use it with any new partner?**

## 209.7. What must a recurrence carry to a new partner?

Keep $a>0$ and $0<e<1$. Give the first contribution a report $f(u)$ and the second a report $g(v)$. I can now ask the question of [Addendum 186, §2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html) directly. Do the continuations permitted by the enclosure distinguish two inputs that I propose to replace by one answer?

**Theorem 209.6 (Separate reuse).** Admit every new pairing of the two contributions. Require the receiving count to be recovered solely from the two separate reports. If

$$
L(u+v)=G(f(u),g(v))\qquad\text{for every }u,v,
\qquad (209.12)
$$

then both $f$ and $g$ are injective. Conversely injective reports suffice. On the finite clocks of §209.5 each report then needs all $2K$ places.

**Proof.** Suppose $f(u)=f(u')$. Choose $v=-u$. The count at $u+v$ is its unique minimum $a(1-e)$ modulo one turn. The same report paired with the same partner must give that minimum again. Thus $\cos(2\pi(u'-u))=1$, so $u'=u$. Choose $u=-v$ to test the second report. The same argument works on the finite grid since it contains the negative of every mark. Conversely invert the reports on their images and add the recovered marks. $\square$

**Why did I need only one reading here?** In §209.4 I had to distinguish two alignments at a starting place I did not choose. Here I can choose the partner that tests a proposed identification. The enclosing comparison decides the answers available to me.

The proof uses one property of $L$. A single value, $L(0)$, identifies one mark. On any additive commutative group of marks, a partner can move the proposed mark to zero. The same separate replacement criterion follows for every reading with this property.

On the four-place clock the row of counts against successive partners is a cyclic shift of $(4,10,16,10)$. Each row puts its four in a different column. To merge two rows I would have to give the wrong answer to at least one partner.

I can permit every pair as an input and retain just $F(u,v)$ after pairing. That procedure reproduces the entire marked area law. But $F(u,v)=F(u+h,v+h)$. I cannot recover two injective reports from that one answer.

I have established the extra requirement under which both marks must survive. **What is the architecture of those marks when I include every closure of the same size?**

## 209.8. What disappears when the orbit becomes circular?

Let $j$ vary from $-1$ to $1$ with $e=\sqrt{1-j^2}$. Keep both senses of circulation. At $j=0$ retain the regularized radial return, including which part of the cycle is being occupied. The same comparison of phase and direction continues through that limit. This specifies how the two halves of the family meet.

Turn (209.1) back to the external reference. Write $P(t)=\exp(2\pi i t)$, with $t$ in turns, and let $z$ denote the complex position in the plane.

$$
z/a=P(d)\,[\cos E-e+i j\sin E].
\qquad (209.13)
$$

At $j=1$ this gives $P(m+d)$. At $j=-1$ it gives $P(-(m-d))$. Count forward in each sense. The surviving clocks are exactly $p_+$ and $p_-$ of §209.3. The separate perihelion direction has disappeared at either end. The two senses remain distinct.

**Theorem 209.7 (The surviving turns).** Let $R$ denote one complete advance of $m$ and $D$ one complete change of $d$. For reversible closed comparisons that compose and survive continuous deformation through this family, the complete residue of $pR+qD$ is

$$
R-D=0,\qquad R+D=0,\qquad \chi(p,q)=(p+q)\bmod 2.
\qquad (209.14)
$$

**Proof.** At the positive circular end $(1,-1)$ holds the surviving clock fixed throughout. At the negative end $(1,1)$ does so. Their integer combinations have even coordinate sum. Conversely when $p+q$ is even,

$$
(p,q)=\frac{p-q}{2}(1,-1)+\frac{p+q}{2}(1,1).
\qquad (209.15)
$$

Each half of the marked family is a disk of closure labels times its surviving circle. The overlap retracts to the product of the two interior circles. Gluing the two halves kills exactly the two indicated loops by the van Kampen theorem. The odd class is also exhibited by the continuous transport in §209.11. $\square$

A revolution counter can keep every lap. Here I asked which record persists when I allow the closed comparison itself to change continuously across the family.

## 209.9. How many ordinary turns can one fine cycle cover?

Forget the phase $m$. Each interior $j$ has a circle of directions. At each end the whole direction circle becomes one label. The resulting space of oriented closures at fixed size is a sphere. A convenient representation is

$$
(w,j)=(\sqrt{1-j^2}\,P(d),j),\qquad |w|^2+j^2=1.
\qquad (209.16)
$$

Restore the phase. Use $p_+$ on the disk containing the positive end and $p_-$ on the disk containing the negative end. As I change the direction $d$ once around their overlap, the change of clock makes two turns.

$$
p_+-p_-=2d.
\qquad (209.17)
$$

**Theorem 209.8 (The connected cyclic refinements).** Over this same sphere let the finer mark on each closure range over a connected circle. Require a continuous, unbranched covering of the ordinary clock that respects cyclic composition up to choices of origin. Orient it to have positive degree $r$. If its transition has winding $\ell$, then

$$
r\ell=2,\qquad (r,\ell)=(1,2)\quad\text{or}\quad(2,1).
\qquad (209.18)
$$

**Proof.** Lift the transition along the equator to real turns $L(t)$ with $L(1)-L(0)=\ell$. The two changes of clock origin extend over disks, so their lifts $a(t),b(t)$ have zero net change. Agreement with (209.17) makes $rL(t)+a(t)-b(t)-2t$ continuous and integer valued. Its change is zero. Subtract the endpoint values. The positive divisors of two give (209.18).

Two transitions of the same winding differ by a periodic real phase. Extend that phase over a disk by multiplying it by the radial fraction and absorb it into the origin. Thus each winding gives one circle bundle up to isomorphism. The ordinary clock realizes the first choice. The next section constructs the second. $\square$

For the classification by transitions see [A. Hatcher, *Vector Bundles and K-Theory*, Proposition 1.11](https://people.math.harvard.edu/~dafr/M392C-2012/Readings/Hatcher.pdf#page=19), applied to a complex line.

The integer two came from comparing the two circular limits. With only one sense, the base is a disk with a single clock chart. One repeatedly occupied ellipse gives still less of this comparison.

## 209.10. Where does the Hopf fibration enter?

Assign the two contributions the shares $(1+j)/2$ and $(1-j)/2$. Their sum is one and their difference is $j$. Write the marks with these squared magnitudes. The minus sign fixes the convention for perihelion.

$$
A=\sqrt{\frac{1+j}{2}}\,P(u),\qquad
B=-\sqrt{\frac{1-j}{2}}\,P(v),\qquad |A|^2+|B|^2=1.
\qquad (209.19)
$$

At the positive end the second mark disappears. At the negative end the first disappears. Conversely each unit pair fixes the shares and the phase of each nonzero entry. This realizes the finer family as $S^3$.

**Theorem 209.9 (The orbital Hopf comparison).** Forgetting common phase gives the surjection

$$
H(A,B)=(-2A\overline B,\ |A|^2-|B|^2)=(eP(d),j)\in S^2.
\qquad (209.20)
$$

Two unit pairs have the same label exactly when they differ by one common unit factor. Keeping the label and both squares $A^2,B^2$ leaves exactly the two presentations $(A,B)$ and $(-A,-B)$.

**Proof.** The sum of the squared label coordinates is $(|A|^2+|B|^2)^2$. Every label is attained by (209.19) with $u-v=d$. For equal labels the shares and the mixed products agree. If $(C,D)$ is the second pair, multiply out $t=C\overline A+D\overline B$. Then $tA=C$, $tB=D$ and $|t|=1$. At least one component is nonzero, so $t$ is unique. Conversely the common factor cancels in (209.20). Keeping both squares requires $t^2=1$. $\square$

In the positive chart set $A$ real and positive. In the negative chart set $B$ real and negative. On the overlap the second representative is the first multiplied by $w/|w|=P(d)$. Its squares change by $P(2d)$. The finer transition turns once and its ordinary image turns twice.

This is the Hopf fibration of [Addendum 195, §§4–8](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html). The marked ordinary family is $S^3/\{\pm1\}=\mathbb{RP}^3$. The three questions now have distinct answers. A closure has a label on $S^2$. A closure with a place in its cycle has a label in $\mathbb{RP}^3$. Keeping the two marks available for separate replacement lifts this record to $S^3$.

**The sphere here labels whole orbital closures.** The sphere used to read gravitational area in [Addendum 208](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md) answers a different question.

## 209.11. What returns after one orbit?

Keep the directed reference $d$ fixed. Start with either fine presentation. Advance the ordinary anomaly by $t$ turns. The continuous lift is

$$
(u(t),v(t))=(u_0+t/2,v_0+t/2).
\qquad (209.21)
$$

**Theorem 209.10 (Transport of the marks).** One ordinary return reverses both fine marks. Two restore them. No continuous rule can select a single fine presentation for each ordinary marked record, even around one fixed interior closure.

**Proof.** Equation (209.21) projects to the required advance. Two continuous lifts of a doubled mark agreeing initially have difference either zero or half a turn at each instant. Continuity keeps that difference zero. Thus (209.21) is forced once I choose the initial presentation. At $t=1$ the ordinary endpoint is unchanged while the lift has reversed. A continuous choice on the ordinary circle would have to give the same initial and final presentation. $\square$

Advancing the direction one turn while holding phase fixed gives $(u_0+1/2,v_0-1/2)$, the same reversal. Advancing phase and direction together gives a whole turn in the first mark and no change in the second. This recovers the parity of (209.14).

**Does a count of two labels per place already require two returns?** Give each of $n$ places two tags. At the end of a lap either keep the tag or exchange it. Starting at zero the two records after $k$ steps are

$$
(k\bmod n,0),\qquad
(k\bmod n,\lfloor k/n\rfloor\bmod 2).
\qquad (209.22)
$$

Their ordinary histories agree at every step. Their first positive return times are $n$ and $2n$. The first arrangement has two separate cycles. The second has one cycle.

For the classical double cover of the regularized planar Kepler flow see [A. Moreno, *Contact geometry in the restricted three-body problem*, Proposition 4.3](https://arxiv.org/abs/2101.04438).

In [Addendum 158, §§5–8](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-158-bound-closure-occurs-before-force-and-gravitational-geometry.html) one can take $n=4N^3$. Neither this total nor the number of tags specifies how the final place rejoins the first. That requires a rule for continuation. The connected double cover supplies precisely such a rule.

## 209.12. Does the repeated orbit create an ellipse or a Hopf fiber?

The same occupancy supports two different readings. To see exactly what the focus reading keeps, write $r=\sqrt{(1+j)/2}$, $s=\sqrt{(1-j)/2}$. Then $2rs=e$. In this section $r,s$ are the magnitudes of the two marks.

**Theorem 209.11 (The focus reading).** For the pair in (209.19),

$$
\begin{aligned}
z/a=(A+\overline B)^2
&=P(d)\,[r^2 P(m)+s^2\overline{P(m)}-2rs]\\
&=P(d)\,[\cos E-e+i j\sin E].
\end{aligned}
\qquad (209.23)
$$

After an advance of $t$ ordinary turns put $q=P(t)$. The entire position record is

$$
Z(q)=A^2 q+2A\overline B+\overline B^{\,2}\,\overline q.
\qquad (209.24)
$$

**Proof.** Expand the square. Since $2u=m+d$ and $2v=m-d$, factoring out $P(d)$ gives the first line. Use $r^2+s^2=1$ and $r^2-s^2=j$ for the second. In the advance multiply both components by $P(t/2)$ and expand again. $\square$

**Four and sixteen again.** Absorb $\sqrt a$ into the two magnitudes. At the starting mark take $\sqrt a A=3$ and $\sqrt a B=-1$. Then $a=10$, $j=4/5$ and $e=3/5$. Reversing the second mark leaves the separate squares nine and one. Compare the two complete readings with $\theta=2\pi t$.

$$
z_\pm(\theta)=10\cos\theta+8i\sin\theta\ \pm6.
\qquad (209.25)
$$

At zero the two positions are four and sixteen on the positive real ray. Their perihelia point in opposite directions. Reversing both original marks changes no term of (209.24).

Repeated occupancy makes the focus relationship readable as an ellipse. Comparing the separately reusable marks across the completed family gives the Hopf representation. A second trip around the same ellipse supplies no new distinction between opposite presentations.

## 209.13. How many positions recover the ordinary record?

Suppose I give you the common size, a fixed external frame and the anomaly advances from the starting mark. I withhold both circular reports, the eccentricity and even the sense of circulation. Each reading gives both components of position.

**Theorem 209.12 (Three positions).** Any three distinct prescribed anomaly offsets recover the entire ordinary marked record. No two prescribed offsets suffice uniformly over the completed family.

**Proof.** On $|q|=1$, multiply (209.24) by $q$.

$$
qZ(q)=A^2q^2+2A\overline B q+\overline B^{\,2}.
\qquad (209.26)
$$

Two such quadratics agreeing at three different points coincide. Their coefficients give both squares and the mixed product. The magnitudes of the squares give the shares. Thus the label and ordinary clock of Theorem 209.9 are determined, including at either circular end.

For two different offsets choose the midpoint of their shorter arc as the new origin. The two advances are now $q=\exp(\pm i\delta)$ with $0<\delta\le\pi/2$. Choose $r,s\ge0$ with $r^2+s^2=1$, $2rs=\cos\delta$ and $r^2-s^2=\sin\delta$. Compare

$$
(A,B)=(r,-s),\qquad (C,D)=(is,ir).
\qquad (209.27)
$$

The balances are opposite and nonzero. Subtract the second position from the first.

$$
Z_{A,B}(q)-Z_{C,D}(q)=q+\overline q-4rs=0
\qquad (209.28)
$$

at both offsets. Undoing the common change of origin preserves this agreement. The ordinary records are different. $\square$

In §209.4 I supplied the circular reports and asked for two scalar counts. Here I supplied only positions at known anomaly offsets. In both experiments the whole ordinary record can be recovered. Even knowing $Z(q)$ for every $q$ leaves the common reversal unreadable.

An observation at a prescribed elapsed time is a further problem. Converting that time to an anomaly offset already uses the receiving measure of §209.2.

## 209.14. What can a second occurrence reveal?

Take two ordinary records with presentations $(u,v)$ and $(s,t)$. Ask for the crossed record $[u,t]$. Reversing just the first presentation gives $[u+h,t]$. The quarter-turn count distinguishes these for an eccentric comparison. Reverse both presentations and $[u+h,t+h]=[u,t]$.

**Theorem 209.13 (A shared alignment).** For these two fixed ordinary records, if all four choices of presentation are admitted, there are exactly two crossed answers. One relative alignment suffices to specify the answer.

**Proof.** Simultaneous reversal pairs the four choices into two classes. The count test of Theorem 209.3 distinguishes the classes. $\square$

Allow one whole to enter two copies of the comparison. The joint class of $(x,x)$ under simultaneous reversal is independent of which presentation of $x$ I start with. After just one copy returns, the joint class is that of $(\tau x,x)$. The two ordinary endpoints still agree. The alignment has changed.

**A numerical test.** Let the enclosure admit the exchange of [Addendum 206, §7](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html) between a nonzero contribution $A$ and a retained reference $C$ in the same units. Apply it to the real and imaginary entries separately.

$$
A'=(3A+4C)/5,\qquad C'=(4A-3C)/5.
\qquad (209.29)
$$

The sum of the two squared magnitudes is unchanged. Reversing $A$ alone changes the first reading by

$$
\left|\frac{3A+4C}{5}\right|^2-
\left|\frac{-3A+4C}{5}\right|^2
=\frac{48}{25}\operatorname{Re}(A\overline C).
\qquad (209.30)
$$

Prepare $C=A_0$ and hold it fixed as $A$ returns. In units of $|A_0|^2$ the first output reads $49/25$, then $1/25$, then $49/25$. Reversing the reference with the contribution erases the difference.

This test specifies the extra comparison. A retained direction in the orbital plane alone gives no such second mark. The three numbers are consequences of the exchange rule.

## 209.15. How much of the alignment must the whole carry?

Give me three ordinary records. For the moment choose a representative of each. Let zero mean I kept that representative and one mean I reversed it. Compare each pair by adding its two entries modulo two. Read the pairs in the order $12,23,31$.

| Choices of presentation | Three comparisons |
|:---|:---|
| $000$ or $111$ | $000$ |
| $001$ or $110$ | $011$ |
| $010$ or $101$ | $110$ |
| $011$ or $100$ | $101$ |

The third comparison was already fixed by the first two. Four possible reports suffice to keep every relationship. I would need eight to retain all the choices individually.

**Theorem 209.14 (The alignment count).** Fix $n$ ordinary records and admit both presentations independently at each. Specify which pairs to compare by the edges of a graph. Let $c$ be its number of connected components, counting isolated records. Then

$$
\#\{\text{alignment reports}\}=2^{n-c},\qquad
\#\{\text{presentations per report}\}=2^c.
\qquad (209.31)
$$

**Proof.** Two choices $b,b'$ give the same reading on edge $ij$ exactly when $b_i+b_i'=b_j+b_j'$ modulo two. This difference is constant along every path. Conversely reversing every choice in any one component changes no comparison. Thus the choices giving one report correspond bijectively to one binary choice per component. Divide $2^n$ by $2^c$. $\square$

Join two internally aligned groups by a single new comparison. The number of components falls by one. If both joins are admitted, the number of reports doubles. This is one new enclosing distinction even though every earlier relationship can stay fixed.

The temporary representatives label the two choices at a fixed tuple. A rule choosing one alignment continuously for every possible pair would, on fixing the second member and one of its presentations, select a continuous lift of the first. Theorem 209.10 excludes that rule. An enclosure can retain the alignment jointly wherever it needs the comparison.

## 209.16. Would the gravitational extension count see the reversal?

In [Addendum 208, §§8–10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md) I kept the surrounding record and counted its compatible completions. Now let $Y$ be the finite domain of complete records and $X$ the retained records, with restriction $r:Y\to X$. Admit involutions $\tau_Y,\tau_X$ at the two boundaries and require

$$
r(\tau_Y y)=\tau_X r(y).
\qquad (209.32)
$$

Write $[x]$ for the class of $x$ under reversal and $\bar r$ for the resulting restriction on classes.

**Theorem 209.15 (Conditional multiplicity).** When $\tau_X x\ne x$, the following map is a bijection, with no independence requirement on the extensions.

$$
r^{-1}(x)\longrightarrow \bar r^{-1}([x]),\qquad y\longmapsto[y].
\qquad (209.33)
$$

If every retained record changes under reversal and $X$ is nonempty, the mean compatible enclosing multiplicity satisfies

$$
\bar K=\frac{|Y|/2}{|X|/2}=\frac{|Y|}{|X|}=e^P.
\qquad (209.34)
$$

**Proof.** Each extension class over $[x]$ has a representative restricting to $x$ or to $\tau_X x$. Reverse it in the latter case. Exactly one representative now restricts to $x$. If reversal changes every retained record, (209.32) forces it to change every complete record too. Both totals halve. $\square$

**Corollary 209.15.1 (The last reference).** For $\tau_X x=x$ let $F_x$ count the extensions over $x$ fixed by reversal. Then

$$
2|\bar r^{-1}([x])|=|r^{-1}(x)|+F_x.
\qquad (209.35)
$$

**Proof.** Reversal now acts inside this fiber. Each fixed extension contributes one class. Every remaining pair contributes one class. $\square$

If the last reference disappears, two opposite completions can leave just one answer. While the reference survives, I can lose half of both absolute counts and preserve **every** conditional count. Even an exact comparison of gravitational support across shells can miss that change.

## 209.17. What returned?

In the first row I read four. In the second I read sixteen. The two separate circular reports were identical in both rows. If I had allowed those reports to replace the whole relationship, I would have lost a distinction required by the marked area law.

In the fourth row I read four again. This time every ordinary continuation agrees with the first row. Advance the phase, turn the orbital direction, record the entire ellipse or repeat the comparison for any number of orbits. Each new reading is still a function of the same ordinary record. Even a choice of the next comparison based on earlier answers agrees at every step.

**Does gravity require the two contributions to survive separately?** The ordinary marked family realizes the stated Kepler counts. Under the free compatible reversal of §209.16 it also preserves all the conditional extension counts. Those requirements alone leave the common reversal unresolved.

A larger enclosure can retain one relationship between two occurrences. It can distinguish a return in one branch relative to the other without assigning each branch its own independently reusable mark. When every new pairing must be answered from the two contributions separately, Theorem 209.6 forces both full marks. In the completed planar family the unique nontrivial connected cyclic refinement is the Hopf fibration.

In [Addendum 207](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md) I asked which readings belonged to one occurrence. Here I had to ask **what the next enclosing comparison must be able to do with that occurrence**.

One ordinary turn changes $(A,B)$ to $(-A,-B)$. The product $-2A\overline B=eP(d)$ stays fixed. For an eccentric orbit, an advance of perihelion changes precisely this directed reading. The common reversal contributes zero to that advance.

**The ellipse represents the occupied focus relationship. The Hopf fibration represents the finer marks that separate replacement requires. Which relationship survives is decided by the enclosure.**

### Formal verification

Lean checks the finite and continuous mark comparisons, the sharp sampling bound, the Hopf fibers and chart changes, the winding equation for lifted transitions, continuous transport, position recovery, alignment counts and extension bijection. The gluing of the completed family, the passage to real lifts on the equator and the physical identification of the receiving measure are given in the text.
