---
r2d_id: "addendum-206"
title: "R²D Addendum 206 — π Before Geometry"
subtitle: "Which reciprocal exchange selects the circle?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 206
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

**I counted sixteen possibilities. Six of them gave me the same answer. I repeated the comparison independently. How close did I come to π?**

## 206.1. Where is the circle in the sixteen?

Give each of four distinguishable places either of two marks. Count the places bearing the first mark. The five possible answers are zero through four. How many assignments can replace one another at each answer?

| Places bearing the first mark | 0 | 1 | 2 | 3 | 4 |
|:---|---:|---:|---:|---:|---:|
| Compatible assignments | 1 | 4 | 6 | 4 | 1 |
| Multiplicity relative to the middle | $1/6$ | $4/6$ | $1$ | $4/6$ | $1/6$ |

At the middle reading I replace six assignments with One. I keep the six as the multiplicity of that One. If I counted only the five answers, I would have lost the comparison I am about to make.

Make a second copy. Permit every assignment of the first to meet every assignment of the second. There are $16^2$ joint assignments. The two middle readings together have $6^2$ compatible assignments. In the common imbalance unit of [Addendum 198, §1](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html), each step has size $1/\sqrt{2}$ in each comparison. The joint unit is $1/2$. I obtain

$$
\frac{1}{2}\frac{16^2}{6^2}=\frac{32}{9}.
\qquad (206.1)
$$

I have counted no circumference. I have measured no radius. I have specified which assignments can occur together, which assignments give the same answer and the unit in which I compare their multiplicities.

The $32/9$ is the upper end of an interval. The lower end is $28/9$. I can narrow the interval as far as I please by increasing the count. Before asking which geometry represents the answer, I can ask whether the count itself specifies one number.

[Addendum 204](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html) asked when the ones can be replaced separately. I granted that permission when I counted $16^2$. If I require the second assignment to repeat the first, I have only sixteen joint assignments and six joint middle assignments. The separate lists are identical in both comparisons.

**Can I establish the existence of that number without using π?**

## 206.2. How much of π have I counted?

Take $2m$ places, $m\geq1$. Let $\pi_m$ report the number $j$ bearing the first mark. The subscripted $\pi_m$ is a classification map. Write

$$
W_{m,j}=|\pi_m^{-1}(j)|=\binom{2m}{j},\qquad B_m=W_{m,m}.
\qquad (206.2)
$$

There are $4^m$ assignments and $B_m$ is the largest multiplicity. Keep the imbalance spacing $1/\sqrt m$. Two independently admitted comparisons give

$$
I_m=\frac{1}{\sqrt m}\sum_{j=0}^{2m}\frac{W_{m,j}}{B_m},
\qquad U_m=I_m^2=\frac{16^m}{m B_m^2}.
\qquad (206.3)
$$

The spacing fixes the scale of the comparison. Doubling both units would multiply $U_m$ by four. No physical length has been assigned.

**Theorem 206.1 (enclosing the coefficient).** Put $L_m=U_m(1-1/(4m))$. The intervals $[L_m,U_m]$ are strictly nested. They contain exactly one common number. In the units of (206.3) that number is $\pi$.

**Proof.** Cancel the factorials in $B_{m+1}/B_m=2(2m+1)/(m+1)$. Then $U_1=4$, $L_1=3$ and

$$
\begin{aligned}
U_{m+1}&=U_m\left(1-\frac{1}{(2m+1)^2}\right),\\
L_{m+1}-L_m&=\frac{U_m}{4m(2m+1)^2},\\
U_m-L_m&=\frac{U_m}{4m}\leq\frac{1}{m}.
\end{aligned}
\qquad (206.4)
$$

The upper count decreases. The lower count increases. Their difference tends to zero. Completeness gives the common number $\inf_{m\geq1}U_m$. So far I have used only the recurrence and the order of the real numbers.

Now identify the number. Expanding the same factorials gives

$$
U_m=\left(2+\frac1m\right)
\prod_{j=1}^{m}\frac{(2j)^2}{(2j-1)(2j+1)}.
\qquad (206.5)
$$

By the Wallis product the limit is $2(\pi/2)=\pi$. Since $I_m>0$, its limit is $\sqrt\pi$. $\square$

At $m=100$ the count gives $3.14158278\leq\pi\leq3.14945643$. At $m=10{,}000$ it gives $3.14159265\leq\pi\leq3.14167120$. I rounded the endpoints outward.

The first calculation defines the coefficient by counts. The second identifies it with the familiar constant. Neither calculation shows that a change of reference must preserve a circle.

## 206.3. Does a square on every reference give me a circle?

[Addendum 190, §7](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) obtained square scaling by reversing a balanced return against a fixed reference. I now have two independently variable marks. Suppose I pass the test along every direction. Have I fixed the comparison between directions?

[Theorem 199.4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html) compared directions within a quadratic family. I now ask what requires the family itself to be quadratic. For that I need to test the parallelogram identity $Q(u+v)+Q(u-v)=2Q(u)+2Q(v)$ across different directions.

For signed integer pairs $x=(r,s)$ and $y=(p,q)$ put

$$
d=rp+sq,\qquad w=rq-sp,\qquad Jx=(-s,r).
$$

Give the comparison $M=2(d^2+w^2)$ distinguishable labels in order. Put the first $K(x,y)$ in one class and all remaining labels in the other, where

$$
K(x,y)=\min\{M,\max\{0,3d^2-w^2\}\}.
\qquad (206.6)
$$

**Proposition 206.2 (reciprocity without a common quadratic count).** The count is reciprocal, unchanged by reversing either mark and complementary under $J$. It has exact square scaling on every integer ray. For a fixed $y$ it can fail the parallelogram identity.

**Proof.** Interchange the marks. The sign of $w$ changes. Reverse either mark. Both signs change. In each case the two squares are preserved. Replacing $x$ by $Jx$ interchanges the squares. The two unclipped counts sum to $M$, and clipping both to $[0,M]$ preserves that sum. Multiplying $x$ by $n$ multiplies both counts and the clipping interval by $n^2$.

Hold $y=(2,1)$ fixed. Write $Q(x)=K(x,y)$.

| Setting $x$ | $(1,0)$ | $(0,1)$ | $(1,1)$ | $(-1,1)$ | $(2,1)$ |
|:---|---:|---:|---:|---:|---:|
| $Q(x)$ | 10 | 0 | 20 | 0 | 50 |
| Total | 10 | 10 | 20 | 20 | 50 |

Take $u=(1,1)$ and $v=(1,0)$. I now have

$$
Q(u+v)+Q(u-v)=50,\qquad 2Q(u)+2Q(v)=60.
\qquad (206.7)
$$

Thus the two counts disagree. $\square$

I can grant reciprocal exchange, complementary totals and the square on every ray and still obtain fifty where the common quadratic comparison requires sixty. What did I fail to compare?

## 206.4. Which nine comparisons did I leave out?

Let the marks belong to an additive commutative group. Let $Q$ be an even real score with $Q(0)=0$. I use real scores so that I can also compare counts expressed in different common units. Take the return $X$ and the reference $B$,

$$
X=(u,v,-u-v),\qquad B=(u,v,u+v).
\qquad (206.8)
$$

The three marks of $X$ sum to zero. Each position in $X$ meets each position in $B$ once. Hold $B$ fixed and reverse $X$. For the example of §206.3 the two tables, with the positions of $X$ down the rows, are

$$
\begin{pmatrix}80&50&130\\50&40&100\\10&20&0\end{pmatrix}
\qquad
\begin{pmatrix}0&0&10\\0&0&20\\130&100&200\end{pmatrix}.
$$

I count 480 and 460. The three marks close in both cases. The next comparison distinguishes the two closures.

**Definition.** Write the difference of the two totals as

$$
D(u,v)=\sum_{i,j=1}^3\big[Q(B_j+X_i)-Q(B_j-X_i)\big].
\qquad (206.9)
$$

The mixed reversal test passes when $D(u,v)=0$. The receiving boundary can then replace the two orientations for the purpose of the mean score. It need not replace them for every purpose. With a two-mark return $u,-u$, reversal merely permutes the two rows.

The same comparison works with unequal meeting counts. Let there be $M$ meetings distributed in any fixed way over the nine cells. Cycle the two placements independently through all three positions. Each original meeting sees all nine pairs once. The pooled difference is $M D(u,v)$ in $9M$ meetings.

**Theorem 206.3 (mixed reversal).** Put $F(x)=Q(2x)$. Then

$$
\begin{aligned}
D(u,v)&=F(u)+F(v)-F(u+v)\\
&\quad+2Q(u+v)-2Q(u-v),\\
D(u,v)+D(u,-v)&=2F(u)+2F(v)-F(u+v)-F(u-v).
\end{aligned}
\qquad (206.10)
$$

**Proof.** The entry $Q(y+x)-Q(y-x)$ is symmetric in $x,y$ by evenness and changes sign when either argument is reversed. Put $w=u+v$. The entries at $(u,w)$ and $(-w,u)$ cancel. So do those at $(v,w)$ and $(-w,v)$. The three diagonal terms and the two remaining entries give the first identity. Replace $v$ by $-v$ and add to obtain the second. $\square$

If $F=4Q$, the difference is $-2$ times the discrepancy in (206.7). In the table I read $-2(50-60)=20$. The second identity lets me dispense with the assumption $F=4Q$.

## 206.5. What remains when I cannot divide a mark?

If both tests in (206.10) pass for every $u,v$, the doubled count $F$ satisfies

$$
F(u+v)+F(u-v)=2F(u)+2F(v).
\qquad (206.11)
$$

When every mark has a half in the same comparison, apply (206.11) to halves to obtain the identity for $Q$. On integer marks I do not always have that permission.

**Theorem 206.4 (the unreplaced parity).** All mixed reversal tests pass if and only if

$$
Q(x)=P(x)+H(x),\qquad P(x)=\tfrac14 Q(2x),
\qquad H(x+2y)=H(x),
\qquad (206.12)
$$

where $P$ satisfies the parallelogram identity and $P(0)=H(0)=0$. The decomposition is unique.

**Proof.** By (206.11), $P$ satisfies the identity. Hence $P(2x)=4P(x)=Q(2x)$. Subtract the reversal formula for $P$ from that for $Q$. The doubled terms for $H$ vanish, leaving $H(u+v)=H(u-v)$. Take $u=x+y$, $v=y$. Conversely the two arguments of every meeting differ by twice a mark. The remainder cancels in each meeting and the quadratic part passes by (206.10). In any such decomposition $H(2x)=H(0)=0$, which fixes $P$ and then $H$. $\square$

**Corollary 206.4.1.** On $\mathbb Z^2$ it suffices to test every $u$ against $v=(1,0)$ and $(0,1)$. Once these two families pass, the three calibrations

$$
Q(2x)=4Q(x),\qquad x=(1,0),(0,1),(1,1)
\qquad (206.13)
$$

are necessary and sufficient for $Q$ itself to satisfy the parallelogram identity.

**Proof.** Since $D(u,-v)=D(-u,v)$, (206.10) gives (206.11) in each coordinate. The second difference of $P$ in that coordinate is twice its unit value. Subtract the two pure squares. What remains is affine in each coordinate separately. Evenness and the zero value at the origin leave just a multiple of $rs$. This polynomial satisfies the full identity. Subtracting it in the two tested directions gives periods $(2,0)$ and $(0,2)$ for $H$. Thus all tests pass by Theorem 206.4. Each calibration sets one value of $H$ to zero. Every lattice point agrees modulo doubles with exactly one of $(0,0),(1,0),(0,1),(1,1)$. The value at $(0,0)$ already vanishes. Necessity follows by setting $u=v$ in the identity for $Q$. $\square$

For example, $(r+s)^2+\mathbf{1}_{r\ {\rm odd}}-\mathbf{1}_{s\ {\rm odd}}$ is nonnegative and passes every integer reversal test. At $(1,0)$ I count two. At $(2,0)$ I count four. The count is nonnegative because opposite parities make $r+s$ odd and its square at least one. The calibration at $(1,0)$ would require eight.

## 206.6. Is every answer inside the same circle?

Pass the two families of tests in Corollary 206.4.1 and make the three calibrations. Suppose the counts are nonnegative integers. Put

$$
a=Q(1,0),\qquad b=Q(0,1),\qquad d=Q(1,1)-a-b.
$$

The preceding proof gives $Q(r,s)=ar^2+drs+bs^2$. Take $T=a+b>0$. The axial pair has total $T$ and the diagonal pair has total $2T$. Their normalized differences are

$$
t=\frac{Q(1,0)-Q(0,1)}{T}=\frac{a-b}{T},
\qquad
f=\frac{Q(1,1)-Q(-1,1)}{2T}=\frac dT.
\qquad (206.14)
$$

**Theorem 206.5 (two contrasts).** The quadratic count is nonnegative at every integer setting if and only if

$$
\boxed{t^2+f^2\leq1.}
\qquad (206.15)
$$

Every rational pair satisfying (206.15) occurs in a comparison of this kind.

**Proof.** The axes require $a,b\geq0$. If $a>0$, the setting $(-d,2a)$ gives the count $a(4ab-d^2)$. If $a=0$, the setting $(-(b+1),d)$ gives $-d^2$. Thus $d^2\leq4ab$ in both cases. Conversely, when $a>0$,

$$
4aQ(r,s)=(2ar+ds)^2+(4ab-d^2)s^2.
$$

When $a=0$ the mixed term vanishes. Since $T>0$, the inequality $(a-b)^2+d^2\leq(a+b)^2$ is equivalent to the three requirements $a,b\geq0$ and $d^2\leq4ab$.

Write a rational pair as $(j/m,k/m)$ with $m>0$. Take $a=m+j$, $b=m-j$ and $d=2k$. The assumed inequality gives $d^2\leq4ab$ and the two differences in (206.14) give the requested pair. $\square$

For example, take $(j,k,m)=(3,4,5)$. I obtain $Q(r,s)=2(2r+s)^2$. The two axial counts are eight and two. The diagonal counts are eighteen and two. The differences give $6/10$ and $16/20$, or $(3/5,4/5)$.

I can now construct a table for any rational point in the disk. Does the same enclosing comparison have to admit every one of those tables?

An enclosure admitting only the two unit readings, their signed interchanges and all their mixtures gives the diamond $|t|+|f|\leq1$. It passes the bound. The answer $(3/5,4/5)$ still lies outside its reach.

**Which exchange requires me to admit that answer?**

## 206.7. Which exchange fixes a two-to-one pool?

Begin again with two signed differences divided by their respective totals. Call the pair $z=(t,f)$. Leave the score unspecified.

Let $C$ be the closed set of readings available in the limit of refinement. Each change of reference acts on the retained pair. I require three things.

1. The calibrated reading $e_1=(1,0)$ is available. Both differences lie between $-1$ and $1$. Interchanging the axes and reversing either sign are permitted.
2. Pooling records in common units gives the weighted mean of their readings. All such means are available. Changing reference before or after pooling gives the same reading.
3. A reversible change $A$ preserves the neutral reading and fixes the pool of two copies of $e_1$ with one copy of $e_2=(0,1)$. At least one other reading changes.

In the limit I require pooling for every real weight between zero and one. Thus $C$ is convex. An axis swap fixes a one-to-one pool even on the square. What changes at two to one?

**Theorem 206.6 (the fixed pool).** The action on the readings is unique. It is

$$
\boxed{A=\frac15\begin{pmatrix}3&4\\4&-3\end{pmatrix}.}
\qquad (206.16)
$$

**Proof.** First, pooling with zero gives $A(te_i)=tA(e_i)$ for $0\leq t\leq1$. The midpoint of opposite units gives the negative values. The midpoint of $te_1$ and $fe_2$ is also the midpoint of $z$ and zero. Comparing these two mixtures gives $A(z)=tA(e_1)+fA(e_2)$. Write the linear extension as $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$.

Put $S=a^2+b^2+c^2+d^2$ and $\delta=ad-bc$. I use the polynomial $q(t,f)=t^2+f^2$ to bound the entries. I have not required $A$ to preserve it. Choose $v\in C$ maximizing $q$. Such a point exists by closedness and boundedness. Put $M=q(v)\geq1$. The signed exchange $J(t,f)=(-f,t)$ gives $Jv\in C$. Expansion yields

$$
SM=q(Av)+q(AJv)\leq2M .
\qquad (206.17)
$$

Choose $x,y\in C$ with $Ax=v$ and $Ay=Jv$ by reversibility. The adjugate has the same sum of squared entries. Hence

$$
SM=q(\operatorname{adj}(A)v)+q(\operatorname{adj}(A)Jv)
=\delta^2[q(x)+q(y)]\leq2\delta^2 M .
\qquad (206.18)
$$

Now

$$
S-2\delta=(a-d)^2+(b+c)^2,\qquad
S+2\delta=(a+d)^2+(b-c)^2.
$$

Consequently $2S\leq4\delta^2\leq S^2$. The fixed pool gives $S>0$. Equation (206.17) gives $S\leq2$. Hence $S=2$ and $|\delta|=1$.

If $\delta=1$, then $a=d$ and $b=-c$. Fixing $(2/3,1/3)$ makes the action the identity. If $\delta=-1$, then $a=-d$ and $b=c$. The same fixed pool requires $2a+b=2$ and $2b-a=1$. Thus $a=3/5$ and $b=4/5$. This gives (206.16). $\square$

## 206.8. Does the exchange fill the disk?

I can now answer the question in §206.6. The image of the first unit is $(3/5,4/5)$. It does not belong to the diamond. It belongs to the square, but the square admits $(1,1)$ as well. The exchange would send that reading to $(7/5,1/5)$. No signed difference can exceed its own total.

**Theorem 206.7 (π before geometry).** Under the hypotheses of Theorem 206.6,

$$
C=\{(t,f):t^2+f^2\leq1\},\qquad
\boxed{\lim_{m\to\infty} U_m=\operatorname{area}(C)=\pi.}
\qquad (206.19)
$$

**Proof.** Reverse the second coordinate and apply $A$. The resulting step is

$$
R=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}.
\qquad (206.20)
$$

For example, the first three steps give

$$
(1,0)\longmapsto\left(\frac35,\frac45\right)
\longmapsto\left(-\frac7{25},\frac{24}{25}\right)
\longmapsto\left(-\frac{117}{125},\frac{44}{125}\right).
$$

The numerator pair of $R^ne_1$ over $5^n$ is the real and imaginary pair of $(3+4i)^n$. At $n=1$ the residues modulo five are $3,4$. The next pair is $(3\cdot3-4\cdot4,4\cdot3+3\cdot4)$ modulo five, again $3,4$. Thus every positive step has reduced first-coordinate denominator $5^n$. The steps never repeat.

Equation (206.20) preserves the sum of the two squares. The infinitely many distinct unit readings include pairs arbitrarily close together. Composing one change with the inverse of another therefore gives positive rotations as small as desired. Their repetitions approximate every direction. Closedness supplies the entire unit circle. For any unit reading $p$ and $0\leq\rho\leq1$, the pool

$$
\frac{1+\rho}{2}\,p+\frac{1-\rho}{2}\,(-p)=\rho p
$$

supplies the reading at fraction $\rho$ in that direction. If a reading outside the disk were available, sufficiently close alignment with the first axis would make its first coordinate greater than one.

Conversely (206.16) acts reversibly on the disk and satisfies the specified pooling and fixed-point tests. The disk has area $\pi$ in the calibrated coordinates, with a unit square assigned area one. Theorem 206.1 identifies the same number from the binary comparison. $\square$

The two derivations agree on a number. Their finite objects differ. In (206.3) every pair of imbalances contributes its relative multiplicity. In (206.19) I count the area available to the two contrasts. The equality of their limits requires no identification of an individual assignment with a point in the disk.

## 206.9. Can I recover the count from the two differences?

The relative counts specify proportions. To recover absolute counts, I still have to say how many comparisons I made.

For a nonzero reference $(r,s)$ suppose the corresponding nonidentity exchange fixes the reading in that direction. Repeat the argument of (206.17)–(206.18) with the new fixed direction. The determinant is again negative. Solving $ar+bs=r$ and $br-as=s$ gives

$$
A_{r,s}=\frac{1}{r^2+s^2}
\begin{pmatrix}r^2-s^2&2rs\\2rs&s^2-r^2\end{pmatrix}.
\qquad (206.21)
$$

These actions are available in the closure of the rotations and a sign reversal. Identifying a reference with the exchange that fixes its pool specifies how the reference is read.

Take two distinguishable classes containing $|r|$ and $|s|$ marks, with $r,s$ integers. Make two ordered copies. Admit every pair in the same class and no pair across the classes. Give each admitted pair $T$ distinguishable output records. This is the matching count of [Addendum 184, §2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-184-area-before-radius-in-mathematics-and-physics.html).

**Theorem 206.8 (the matching count).** The specified comparison gives $T(r^2+s^2)$ records. For $z=(t,f)\in C$, the positive share evaluated in this unit gives

$$
\begin{aligned}
Q_z(r,s)
&=\frac{T(r^2+s^2)}2\big[1+(A_{r,s}z)_1\big]\\
&=\frac{T(1+t)}2r^2+Tf\,rs+\frac{T(1-t)}2s^2.
\end{aligned}
\qquad (206.22)
$$

With $Q_z(0,0)=0$ the resulting score satisfies the parallelogram identity.

**Proof.** I count $|r|^2$ ordered pairs in the first class and $|s|^2$ in the second. The pair sets are disjoint. Multiply their sum by $T$ and substitute the first row of (206.21). Adding the scores at the sum and difference of two settings cancels the mixed products between the settings. $\square$

Take the reading $(3/5,4/5)$ again. With $T=10$ equation (206.22) gives $8r^2+8rs+2s^2$. At the reference $(2,1)$ I have five matching pairs, each with ten records. All fifty are in the positive class. At $(1,0)$ eight of ten are positive. The clipped count in §206.3 also gave me fifty at $(2,1)$, but it gave me ten of ten at $(1,0)$.

For rational $t,f$ I can choose a single positive integer $T$ clearing the denominators of all three coefficients. Every setting then has an integer count. For general real readings (206.22) describes the limit in common units.

The mixed reversal in §206.4 constrained a count. The fixed pool in §206.7 constrained a domain of proportions. The matching comparison connects the two. Doubling every exposure doubles the count and leaves both proportions unchanged.

## 206.10. How much area can I recover at finite resolution?

Retain $\pm R^k e_1,\pm R^k e_2$ for $0\leq k\leq n$. Each step adds four distinct readings. A repeat up to a quarter turn would give a return to the first unit after four times the difference in steps, contrary to §206.8.

Pooling fills the inner polygon. For each retained $p$, reversing the change of reference bounds the corresponding coordinate of any reading $z$ by $p^{\mathsf T}z\leq1$. These inequalities enclose the outer polygon.

![Inner and outer polygons after zero, one and six exchanges.](R2D-Reference-Exchange.png)

For consecutive readings $p,q$ in positive order, the outer lines meet at $(p+q)/(1+p^{\mathsf T}q)$. Sum the triangles from the origin to the inner edges and to the two outer segments through each meeting. I obtain

$$
A_-(n)=\frac12\sum_{p,q}\det(p,q),\qquad
A_+(n)=\sum_{p,q}\frac{\det(p,q)}{1+p^{\mathsf T}q}.
\qquad (206.23)
$$

| Steps | Directions | Lower bound | Upper bound |
|---:|---:|---:|---:|
| 0 | 4 | 2.000000000 | 4.000000000 |
| 1 | 8 | 2.800000000 | 3.333333334 |
| 6 | 28 | 3.103360000 | 3.160940326 |
| 32 | 132 | 3.139750003 | 3.142514580 |
| 128 | 516 | 3.141453940 | 3.141662014 |
| 1,024 | 4,100 | 3.141590992 | 3.141593485 |

All comparisons are rational. Determinants order the readings in each quadrant. The decimals are rounded outward. Close pairs of steps give arbitrarily small forward turns in one sense or the other. Repeating such a turn makes the largest gap arbitrarily small. Both areas therefore converge to the count in (206.19).

The first coordinate at step $n$ requires a denominator divisible by $5^n$. No fixed finite grid retains all these distinctions.

## 206.11. What did the orbit create?

Return to the sixteen assignments. Suppose I never occupy one of them. How many assignments give the middle reading?

Six.

The distinction between the six and the One is already defined. The same is true of the joint comparison and its interval $[28/9,32/9]$. I can define the whole sequence of comparisons and the number common to all their intervals before any of the possibilities is occupied.

In [Addendum 198](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html) I counted the area under a multiplicity landscape. Here I have asked what entitles me to draw a circle around the possibilities. I needed to answer two different questions.

**Which counts can replace one another?** The comparison that gave me fifty in place of sixty passed the square test on every separate reference. The nine meetings distinguish the two orientations. If the receiving comparison replaces those orientations at every mixed reference, it requires the quadratic law on doubled marks. The three calibrations carry that law to the original integer marks.

**Which changes of reference can the One sustain?** The diamond admits the separate signed exchanges. It cannot sustain the reversible exchange that preserves pooling and fixes the two-to-one mixture. The disk can. Its area, in the two calibrated units, is the number I counted before I drew it.

Enclosing compatibility specifies which comparisons survive replacement, as in [Addendum 120, §3](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.html) and [Addendum 186, §2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html). Neither the mixed reversal test nor the availability of the unequal exchange follows from calling a completed return One. Each is a statement about what the next comparison can distinguish.

Now let nature occupy the multiplicity. A planet completes a return. Successive returns occupy a relationship that we describe geometrically. The ellipse is our metaphor for that occupied relationship. The planet did not have to find an ellipse already drawn in space.

One additional return may repeat every reading I retained. Another may distinguish a direction I could not previously compare. Both add a return. Only the second adds that distinction. The accuracy with which I can read the enclosing geometry depends on what the succession of returns retains.

The number $\pi$ supplies neither an eccentricity nor a physical ruler. To assign either, I have to specify what is occupied and the reference against which I can read it.

**The repeated orbit creates the enclosing geometry. The multiplicity and π precede the first orbit.**

### Formal verification

Lean counts the assignments, proves the bounds and identifies their unique common limit using the [Wallis product](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Data/Real/Pi/Wallis.lean). It checks the counterexample, the nine meetings, the parity classification, the two families of unit-direction tests, the three calibrations and the rational realizations.

Lean derives the exchange and the general matrix (206.21), verifies a realization, selects the disk, equates its [area](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean) to the limit in (206.19), and checks the matching count and (206.22). The polygon construction and the interpretation of occupancy are given in the text. Separate exact arithmetic checks reproduce the numerical tables.
