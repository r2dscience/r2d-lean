---
r2d_id: "addendum-226"
title: "R²D Addendum 226 — What Makes a Correspondence Spatial or Temporal?"
subtitle: "Ordered agreement, complementary shell readings and the distinction between interval and separation"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 226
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

The complete four-answer comparison of Addendum 221 admits three independent changes at fixed total. Allowing the total to vary restores a fourth reading. It is the unique additive scalar, up to scale, invariant under exchange of the four answers. An enclosing comparison specifies which changes of these four counts may serve as references for one another. If reversal of the three contrasts preserves the common count and every pair of admitted changes has nonnegative signed agreement, the largest admissible family is determined by a quadratic inequality with one positive and three negative terms.

The same family admits a second characterization. Up to a common positive integer scale, a strictly forward timelike report is a sum of two shell readings of distinct directions. A spacelike report is a difference of two such readings. The two operations applied to the same pair give equal squared magnitudes of opposite sign. The integer construction identifies the comparisons that suffice for this distinction. Assignment of a physical clock and ruler requires the enclosing relationship to identify the recurrence, the spatial distinctions and the references in which they can be compared.

## 226.1. The common count and the three contrasts

Let an enclosing boundary admit the joint answers $00,01,10,11$ of two binary classifications. A record counts their occurrences in this order. A change $d=(u,v,w,z)$ is the difference of two records referred to the same classification. Its entries may be signed. The identification of both records as terms of one comparison precedes the subtraction.

**Definition 226.1 (Complete report).** The common count $T$ and the three contrasts $\mathbf X=(X,Y,Z)$ of $d$ are

$$
\begin{aligned}
T&=u+v+w+z, & X&=u+v-w-z,\\
Y&=u-v+w-z, & Z&=u-v-w+z.
\end{aligned}
\qquad (226.1)
$$

Write $p=(T,\mathbf X)$. The first two contrasts compare the rows and the columns. The third compares agreement and disagreement of the two answers. The inverse is

$$
\begin{aligned}
4u&=T+X+Y+Z, & 4v&=T+X-Y-Z,\\
4w&=T-X+Y-Z, & 4z&=T-X-Y+Z.
\end{aligned}
\qquad (226.2)
$$

In particular, two records have the same three contrasts precisely when their four entries differ by a common increment. At fixed $T$ the three contrasts determine the entire record. These are the three independent distinctions of [Addendum 221](../../Addendum221/text/addendum-221-why-three-dimensions.md).

**Proposition 226.1 (Common scalar).** On the group of integer changes, an additive scalar invariant under every permutation of the joint answers is a multiple of $T$.

**Proof.** The four records having just one entry equal to one and the others zero have the same value $a$ by permutation invariance. Additivity gives $aT$ on nonnegative records and then on differences. Every multiple of $T$ has the stated invariance. $\square$

The proposition identifies a common count for a specified reference. It supplies no assignment of seconds. Four molecular switches each completing one return and one representative switch completing four successive returns give the same aggregate count. The distinction required of a clock was established in [Addenda 224](../../Addendum224/text/addendum-224-what-makes-a-return-a-clock.md) and [225](../../Addendum225/text/addendum-225-what-counts-the-returns.md).

## 226.2. Ordered agreement between changes

For nonnegative profiles $a,b$ on the same four labels let $A(a,b)=\sum_i a_i b_i$ count the ordered agreements of [Addendum 219, §2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-219-what-does-the-magic-angle-count.md#L47-L62). The extension to two changes $d=b-a$ and $e=h-g$ has a direct counting interpretation.

$$
A(d,e)=[A(b,h)+A(a,g)]-[A(b,g)+A(a,h)].
\qquad (226.3)
$$

The first bracket counts agreements between corresponding ends and corresponding beginnings. The second counts agreements after exchanging the ends of one comparison. Both brackets count ordinary pairs. A negative difference means that the crossed assignments admit more agreements.

**Definition 226.2 (Reference comparison).** Let $p=(T,\mathbf X)$ and $q=(S,\mathbf Y)$ be the reports of $d$ and $e$. Define

$$
B(p,q)=4A(d,e)=TS+\mathbf X\cdot\mathbf Y.
\qquad (226.4)
$$

The second equality follows by expanding (226.1). It assigns the same weight to each joint answer. The normalized reference $(1,\mathbf 0)$ reads $T$. Its four cells each have weight $1/4$. Taking one whole count per cell gives $(4,\mathbf 0)$ with the same orientation. The reversal of the three contrasts is $p^*=(T,-\mathbf X)$. On cells this sends $d_i$ to $T/2-d_i$. A common doubling clears a possible half. A catalogue at fixed resolution need not admit this reversal.

**Definition 226.3 (Common orientation).** Let $D$ be a catalogue of reports closed under $p\mapsto p^*$. A family $K\subseteq D$ is compatible with a common orientation if

1. $T\geq 0$ for every $p\in K$,
2. $p\in K$ implies $p^*\in K$, and
3. $B(p,q)\geq 0$ whenever $p,q\in K$.

The last condition permits each member to serve as a reference for every other member without reversing the assigned order. This is a requirement on the comparisons admitted by the enclosing One. Symmetry of the numerical agreement count alone would leave the choice of references open.

## 226.3. The largest family with a common orientation

**Theorem 226.1.** Define the signed comparison of a report with its reversed partner by

$$
Q(p)=B(p,p^*)=T^2-X^2-Y^2-Z^2.
\qquad (226.5)
$$

In every reversal-closed catalogue $D$, the unique largest family satisfying Definition 226.3 is

$$
K_D=\{p\in D:T\geq0,\ Q(p)\geq0\}.
\qquad (226.6)
$$

**Proof.** Any admitted $p$ must have nonnegative agreement with the admitted $p^*$. This gives necessity. Conversely, for two reports in (226.6), $T\geq\|\mathbf X\|$ and $S\geq\|\mathbf Y\|$. Hence

$$
B(p,q)\geq TS-\|\mathbf X\|\,\|\mathbf Y\|\geq0.
$$

Reversal preserves both inequalities defining $K_D$. The entire family is therefore compatible and contains every compatible subfamily. $\square$

The negative terms arise together from retaining the common count while reversing each contrast. Omitting reversal changes the result. Every nonnegative four-cell record has nonnegative agreement with every other such record, including records giving $Q<0$.

For a nonnegative record of total $T>0$, put $A=A(d,d)$ and $U=T^2-A$. Among the $T^2$ ordered pairs with replacement, $A$ have equal labels and $U$ have different labels. Equation (226.1) gives

$$
T^2+\|\mathbf X\|^2=4A,\qquad
Q=2(U-A).
\qquad (226.7)
$$

For four equal reference cells the effective fraction of [Addendum 215, §3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-215-the-form-of-an-orbit.md#L101-L118) is $\beta=T^2/(4A)$. Consequently

$$
Q=4A(2\beta-1).
\qquad (226.8)
$$

At the boundary $Q=0$ there are two effective answers out of four. The angle of the profile with the common direction is then $45^\circ$. The magic angle in Addendum 219 compares one of three contributions with their sum. The two angles concern different ordered-pair counts. For signed changes (226.7) remains an identity, with the interpretation of differences given in (226.3).

## 226.4. Order under changes of reference

Call a reference $q=(S,\mathbf Y)$ strict when $S>0$ and $Q(q)>0$. Its reading of $p$ has the sign of $B(p,q)$. Consider first the full domain of integer reports. Equation (226.2) permits a common positive rescaling to give integer cell differences.

**Theorem 226.2 (Order test).** A nonzero report has positive readings at every strict reference if and only if $T>0$ and $Q(p)\geq0$. Strict references can give both signs to the same report if and only if $Q(p)<0$. In the latter case a strict reference also gives zero.

**Proof.** For $T>0$ and $Q(p)\geq0$, the lower bound in Theorem 226.1 is strictly positive against a strict reference. Negating the entire report reverses the sign. If $Q(p)\geq0$ and $T=0$, the report vanishes.

Suppose $R=\|\mathbf X\|^2>T^2$. For integers $k>0$ and $j$ form $q=(kR,-j\mathbf X)$. Then

$$
B(p,q)=R(kT-j),\qquad Q(q)=R(k^2R-j^2).
\qquad (226.9)
$$

The choice $k=1$, $j=T$ gives a tie at a strict reference. Choose $k\geq2\lvert T\rvert+2$ and take $j=kT\pm1$. Since $R-T^2\geq1$, both references satisfy

$$
k^2R-j^2\geq k^2-2k\lvert T\rvert-1>0.
$$

Their readings have opposite signs. $\square$

In the calibrated representation a report of positive $Q$ is timelike, one of negative $Q$ is spacelike, and a nonzero report of zero $Q$ is null. A null report has an invariant order for the chosen orientation and zero balanced interval. A finite catalogue can omit both reversing references of (226.9). Theorem 226.1 continues to apply within that catalogue.

## 226.5. Change of correspondence at fixed margins

Consider changes from an empty record to the two records in the table. The row totals and column totals are both $(8,2)$ in each record.

| Record | $00$ | $01$ | $10$ | $11$ | $(T,X,Y,Z)$ | $A$ | $U$ | $Q$ |
|:---|---:|---:|---:|---:|:---|---:|---:|---:|
| $d$ | 6 | 2 | 2 | 0 | $(10,6,6,2)$ | 44 | 56 | 24 |
| $f$ | 7 | 1 | 1 | 1 | $(10,6,6,6)$ | 52 | 48 | $-8$ |

The change from $d$ to $f$ preserves both sets of marginal totals and changes only the correspondence. The first report has positive readings at every strict reference. The second admits a reversal.

Take as reference the change from $(5,0,0,0)$ to $(0,11,11,11)$. Its report is $(28,-16,-16,-16)$ with $Q=16$. The two brackets of (226.3) give the entire comparison.

| Record | Matched agreements | Crossed agreements | Difference |
|:---|---:|---:|---:|
| $d$ | $11(2+2+0)=44$ | $5\cdot6=30$ | $14$ |
| $f$ | $11(1+1+1)=33$ | $5\cdot7=35$ | $-2$ |

The balanced reading gives ten for both records. The change from $(3,0,0,0)$ to $(0,7,7,7)$ gives a tie on $f$. The reference in the table reverses the order of the empty record and $f$ while retaining the order of the empty record and $d$.

Dividing $(28,-16,-16,-16)$ by four gives $(7,-4,-4,-4)$ with unit $Q$. One full transformation realizing its reading is

$$
\begin{aligned}
s&=X+Y+Z, & T'&=7T-4s,\\
X'_i&=X_i+2s-4T, & i&=1,2,3.
\end{aligned}
\qquad (226.10)
$$

Expansion gives $Q'=Q$. Reversal of the three contrasts before and after the transformation gives its inverse. The transformed reports are $(14,-6,-6,-10)$ and $(-2,2,2,2)$.

## 226.6. Complementary readings of one shell

For a shell of total $m$ and unit direction $\mathbf n$, the two counts in reference $\mathbf u$ are $m(1\pm\mathbf n\cdot\mathbf u)/2$ by [Addendum 204, equation (204.13)](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L186-L193). Their differences at three perpendicular unit references give the components of $m\mathbf n$. The present comparison identifies these three differences with the equally calibrated contrasts of (226.1). This identification is a hypothesis about the enclosing classification.

**Definition 226.4 (Shell reading).** A shell reading is a report $h=(m,\mathbf a)$ with $m\geq0$ and $\|\mathbf a\|^2=m^2$. The empty reading is included. For $k=(n,\mathbf b)$ the two directions are distinct when $n\mathbf a\ne m\mathbf b$.

The two ways of counting six in [Addendum 204, §7](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L216-L227) have the following complete readings.

| Planar marks | $Z$ split | $X$ split | $Y$ split | Report |
|:---|:---:|:---:|:---:|:---|
| $(2,0),(1,1)$ | $4+2$ | $5+1$ | $5+1$ | $h=(6,4,4,2)$ |
| $(2,0),(1,-1)$ | $4+2$ | $5+1$ | $1+5$ | $k=(6,4,-4,2)$ |

Each reading separately gives $Q=0$. The two assignments of the pair give

$$
\begin{aligned}
h+k&=(12,8,0,4), & Q(h+k)&=64,\\
h-k&=(0,0,8,0), & Q(h-k)&=-64.
\end{aligned}
\qquad (226.11)
$$

The first assignment counts both contributions with the same sign in one report. The second compares the two reports from a common origin. The enclosing compatibility specifies which assignment is admitted.

**Theorem 226.3 (Paired interval and separation).** For two shell readings,

$$
Q(h+k)=2(mn-\mathbf a\cdot\mathbf b)=-Q(h-k).
\qquad (226.12)
$$

The common and relative reports are orthogonal for the bilinear form associated with $Q$. Their squared magnitudes are nonzero precisely for distinct directions.

**Proof.** Expand (226.5) and use $Q(h)=Q(k)=0$. The mixed comparison of the sum and difference vanishes since

$$
(m+n)(m-n)-(\mathbf a+\mathbf b)\cdot(\mathbf a-\mathbf b)=0.
$$

For $mn>0$, the identity $\|n\mathbf a-m\mathbf b\|^2=2mn(mn-\mathbf a\cdot\mathbf b)$ gives the sign and equality condition. If either reading is empty, both sides of (226.12) vanish. $\square$

## 226.7. Converse construction in whole counts

**Theorem 226.4 (Two directions).** For an integer report $p$, the following equivalences hold.

1. $T>0$ and $Q(p)>0$ if and only if a positive integer multiple of $p$ is the sum of two integer shell readings in distinct directions.
2. $Q(p)<0$ if and only if a positive integer multiple of $p$ is the difference of two integer shell readings in distinct directions.

**Proof.** Theorem 226.3 and $Q(jp)=j^2Q(p)$ give necessity of the stated signs. Conversely choose a signed coordinate direction $\mathbf e$ for which $s=T-\mathbf e\cdot\mathbf X\ne0$. Such a choice exists for every nonzero report. Put

$$
l=(1,\mathbf e),\qquad w=2sp-Q(p)l.
\qquad (226.13)
$$

Since $Q(l)=0$ and the mixed comparison of $p$ with $l$ is $s$, expansion gives $Q(w)=0$. The common count of $w$ is

$$
2sT-Q(p)=\|\mathbf X-T\mathbf e\|^2\geq0.
$$

Thus $w$ is an integer shell reading. For $T>0$ and $Q(p)>0$, $s$ is positive and $2sp=w+Q(p)l$ is the required sum. For $Q(p)<0$, the right side is a difference of two shell readings. If $s<0$, exchange their order. In each case the directions must be distinct because $Q(p)\ne0$. $\square$

The multiplication in the theorem clears denominators in an exact representation. A finite boundary may restrict the available multiples. The theorem concerns the full integer comparison.

## 226.8. Equivalence of joint realization and reference agreement

Let $L$ contain the reports that can, after positive integer rescaling, be supplied by sums of two shell readings. Allow equal directions and the empty reading. Let $H$ contain the reports $p$ satisfying $B(p,h)\geq0$ for every integer shell reading $h$.

**Theorem 226.5.** In the complete integer comparison,

$$
L=\{p:T\geq0,\ Q(p)\geq0\}=H.
\qquad (226.14)
$$

**Proof.** The first equality follows from Theorems 226.3 and 226.4, including each forward null report as its own sum with the empty reading. Theorem 226.1 gives $L\subseteq H$. For $p\in H$, let $q$ be any strict integer reference. By Theorem 226.4, $jq=h+k$ for two shell readings and $j>0$. Hence

$$
jB(p,q)=B(p,h)+B(p,k)\geq0.
$$

If $Q(p)<0$, Theorem 226.2 supplies a strict reference violating this inequality. The balanced reference excludes $T<0$. This proves $H\subseteq L$. $\square$

**Corollary 226.1.** Suppose the enclosing relationship admits every report supplied by the joint realizations defining $L$ and excludes every report that reverses an admitted shell test defining $H$. Then it admits exactly the middle family of (226.14).

The corollary replaces a maximality requirement by two conditions on the available comparisons. It is the integer counterpart of the self-duality of the Lorentz cone [1]. One side asks which contributions can be counted together. The other asks which changes can retain a common order against all the specified references.

## 226.9. Opposed products and calibrated reference changes

For a unit direction $\mathbf u$, the opposed readings are $p_\pm=T\pm\mathbf u\cdot\mathbf X$. Their arithmetic mean is $T$. Their half-difference is the projection of the contrast. For a shell, these readings are twice the two counts of §226.6. It follows that

$$
\min_{\|\mathbf u\|=1}p_-p_+
=T^2-\|\mathbf X\|^2=Q(p).
\qquad (226.15)
$$

The minimum is attained along $\mathbf X$ whenever it is nonzero. In whole counts, for any nonzero integer direction $\mathbf n$ the excess of the product over the minimum, with its denominator cleared, is

$$
\|\mathbf n\|^2\|\mathbf X\|^2-(\mathbf n\cdot\mathbf X)^2
=\|\mathbf n\times\mathbf X\|^2.
\qquad (226.16)
$$

In §226.5 each axial product for $f$ equals $100-36=64$. The direction $(1,1,1)/\sqrt3$ gives $100-108=-8$. The three axial tests taken separately fail to decide the common order.

Along the direction of the contrast, put $r=\|\mathbf X\|$. Reweight $T-r$ and $T+r$ by $a$ and $1/a$ for $a>0$ as in [Addendum 35, §§16–18](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.md#L555-L650). The product precedes the assignment of a balanced magnitude.

- For $T>r$, the choice $a^2=(T+r)/(T-r)$ cancels the contrast. The common reading becomes $\sqrt{Q(p)}$.
- For $r>\lvert T\rvert$, the choice $a^2=(T+r)/(r-T)$ cancels the common reading. The separation is $\sqrt{-Q(p)}$.
- For a nonzero null report one factor vanishes. Neither cancellation occurs at a finite positive setting.

For the sum in (226.11) the opposed factors are $12\pm\sqrt{80}$. For the difference they are $0\pm8$. The respective products are $64$ and $-64$ before either magnitude is read as eight. These balanced settings require a common calibration and the corresponding reciprocal reference changes. An arbitrary replacement of the observing boundary can change the comparison itself.

## 226.10. Integer marks and complete shell readings

Write the two planar marks of [Addendum 204, §13](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L426-L437) as complex numbers $a,b$. Their complete shell reading at arbitrary scale is

$$
F(a,b)=\bigl(|a|^2+|b|^2,\ 2\Re(\bar a b),\
2\Im(\bar a b),\ |a|^2-|b|^2\bigr).
\qquad (226.17)
$$

**Proposition 226.2 (Determinant comparison).** For two such records,

$$
Q(F(a,b)\pm F(c,d))=\pm4|ad-bc|^2.
\qquad (226.18)
$$

**Proof.** Substitution in (226.5) gives $Q(F(a,b))=0$. In the sum, the mixed terms reduce to $4(|a|^2|d|^2+|b|^2|c|^2-2\Re(ad\,\overline{bc}))$. Theorem 226.3 gives the other sign. $\square$

Equation (226.18) is consistent with the Hermitian determinant representation of a Minkowski vector [2]. Requiring each complete reading to come from a single pair of integer planar marks introduces a further restriction.

**Proposition 226.3 (An obstruction at every positive integer scale).** The first report $p_d=(10,6,6,2)$ of §226.5 admits two distinct shell directions. No positive integer multiple of $p_d$ is a sum of two individual readings (226.17) with integer planar entries.

**Proof.** The sum $(9,6,6,3)+(1,0,0,-1)$ realizes the report. Each summand satisfies Definition 226.4. Since $Q(p_d)=24$, a representation by two integer mark pairs at scale $j>0$ would give integers $r,s$ satisfying $r^2+s^2=6j^2$ by (226.18). The only square residues modulo three are zero and one. Thus three divides both $r$ and $s$, and substitution shows that it divides $j$. Division gives a smaller positive solution, contradicting minimality of $j$. $\square$

At the original scale the exact three-record representation is

$$
p_d=F(2,1+i)+F(1-i,1)+F(0,1).
\qquad (226.19)
$$

The first two records have the same direction. Together they give $(9,6,6,3)$. Two complete directions suffice while the finer integer comparison requires three records. This example distinguishes the number of complete readings from the number of subordinate marks required to realize them.

## 226.11. The physical distinction between an interval and a passage

[Addendum 141, §2](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-141-background-scales-before-motion.md#L66-L89) specifies a joint compatibility $\Gamma_J^{\ell n}$ of oriented distinctions and representative recurrence counts. The enclosing comparison determines which counts can belong to the same occurrence. [Addendum 163, §3](https://github.com/r2dscience/r2d-canon-publication/blob/d28ada5f5a29d3701698466426cf1148aea47eaf/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.md#L79-L114) proposes the quantum recurrence and the cosmic ruler as complementary physical references. Neither unit follows from (226.5).

For the sum in (226.11) the coordinate count is twelve and the balanced endpoint interval is eight. If this report describes one uniform clock passage, the elapsed reading in the specified units is eight. If the two null contributions are instead assigned to successive segments, their two balanced intervals sum to zero. A null segment cannot itself supply the rest reference of a clock.

The distinction persists for strictly positive segment intervals. The two histories of [Addendum 223](../../Addendum223/text/addendum-223-what-is-duration.md) have the same opposed totals $(5,5)$. The successive pairs $(4,4),(1,1)$ give elapsed reading five. The pairs $(4,1),(1,4)$ give four. In each case the enclosing relationship identifies which terms belong to each segment before their balanced magnitudes are added.

The same condition is visible in muscle. Equal site assignments at the beginning and end of a return can be accompanied by different commitments to complementary returns. The unfinished comparison of Addendum 225 retains the tally whenever those commitments distinguish the relevant occurrences. Interpreting the common count as a clock requires that the retained returns be successive, representative and calibrated. Parallel participation alone can change the total.

## 226.12. Conclusion

The enclosing multiplicity determines the permitted correspondences, the comparisons under reversal and the assignments of contributions to a common passage. In the complete comparison, two shell readings of distinct directions supply a timelike interval when counted jointly and a spacelike separation when compared from one origin. The sign is decided by agreement before either physical magnitude is assigned.

The three contrasts arise from the four-answer comparison of Addenda 220 and 221. The agreement argument extends to any number of contrasts. The selection of three, their identification with the shell readings and the availability of a common reference are separate requirements. Recursive replacement alone permits a catalogue containing only the balanced reference and also one containing the reversing reference of §226.5. The two catalogues agree on the margins and differ on the orders they admit.

A physical application must establish the classifications, the available reference changes and the recurrence that defines a passage independently of the proposed order test. A reversal of a strictly forward report under a verified strict reference would contradict that joint identification. Reversing the common orientation throughout preserves the squared comparison. The present construction leaves the direction of history open.

## References

1. D. P. Williamson. [Mathematical Programming I, Lecture 26](https://people.orie.cornell.edu/~dpw/orie6300/Lectures/lec26.pdf#page=2). Cornell University, ORIE 6300. Duality of the second-order cone.
2. J. Bain. [The Coordinate-Independent 2-Component Spinor Formalism and the Conventionality of Simultaneity](https://faculty.poly.edu/~jbain/papers/2Spinors.pdf#page=5). *Studies in History and Philosophy of Modern Physics* **31** (2000), equations (8)–(9).

## Formal verification

The nine Lean 4.19.0 modules contain 167 named theorems. The integer comparisons include the existence of strict tests, the two representation converses, the equality of the joint and reference families and the obstruction for integer marks at every positive integer scale.

| Result | Lean modules |
|:---|:---|
| Complete report, additive invariant and crossed agreements | FourCell, Recount |
| Largest compatible family, order test and transformed readings | Comparison, Order, Frame |
| Opposed products with denominators cleared | Directional |
| Shell identities, integer construction and determinant obstruction | Shell, Difference |
| Equality of joint realizations and common reference tests | Enclosure |

The real normalization of reference factors, the assignment of physical rulers and clocks and the identification of the two contrast systems are treated separately in the text.
