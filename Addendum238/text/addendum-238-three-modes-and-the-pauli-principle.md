---
r2d_id: "addendum-238"
title: "R²D Addendum 238 — Three Modes and the Pauli Principle"
subtitle: "The distinction that a second occupancy must retain"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 238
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

The two occupations in the helium configuration $1s^2$ have a common spatial assignment. The corresponding spin-resolved assignments are distinct. We examine which enclosing comparison requires this difference. Let the dimensions of separate occupation classes multiply and let a common change of one mark preserve the stated return identities. For three complete modes a proposed last occupancy $p$ gives two orders of replacement with the same final counts. Two further comparisons of these replacements have determinant $p^2-1$. If $p>1$, the final counts must support at least two independent expressions, whereas separate composition gives one. Thus the only finite positive capacity is one. Unlimited repetition also satisfies the identities. A nonzero same-orbital spin singlet selects the binary case for the electronic comparison. We derive the exchange sign by replacing a repeated entry, identify the distinction retained by two occupations of a spatial orbital and count the terms of helium, carbon and nitrogen.

## 238.1. Two replacements with the same occupation record

[Addendum 236, §236.9](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-236-the-angular-form-of-an-atomic-orbital.md#L266-L294) determines the angular weights of a single orbital. [Addendum 237, §237.6](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-237-the-radial-form-of-an-atomic-orbital.md#L196-L242) counts $n^2$ spatial expressions of the ideal hydrogenic shell. For more than one occupation a further comparison is required. Which expressions can occur together?

Consider three mutually orthogonal spatial orbitals $A,B,C$. Begin with two occupations of $A$ and one of $B$. Transfer one occupation from $A$ to $B$ and one from $B$ to $C$. The two orders give

$$
\begin{aligned}
(2,1,0)&\longrightarrow(1,2,0)\longrightarrow(1,1,1),\\
(2,1,0)&\longrightarrow(2,0,1)\longrightarrow(1,1,1).
\end{aligned}
\qquad (238.1)
$$

![Two orders of replacement from two occupations of A and one of B to one in each of A, B and C](figures/238-routes.png)

*Figure 238.1. Each dot counts one occupation. The orders refer to successive substitutions in a comparison. A trajectory of an individual electron has not been assigned.*

The test of [Addendum 234, Theorem 234.1](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-234-physical-realization-is-constrained-by-mathematical-compatibility.md#L40-L64) is whether the same subsequent comparison can distinguish the two beginnings. Here we allow a linear response. If the two results span one line, the columns of every subsequent linear comparison must be proportional. Section 238.4 gives a test of this requirement at any proposed last occupancy.

## 238.2. The distinction supplied by the enclosing One

Let two positions admit the labels $a,b$. Consider the enclosing catalogues

$$
\Omega_1=\{(a,a),(b,b)\},\qquad
\Omega_2=\{(a,b),(b,a)\}.
\qquad (238.2)
$$

Each label occurs once in each position in both catalogues. Simultaneous interchange of $a,b$ permutes the two members of each catalogue. Either replacement may recur indefinitely. Every member of $\Omega_1$ repeats a label. No member of $\Omega_2$ does. The separate counts and the recurrence therefore leave the admissibility of repetition undecided.

This is the distinction of [Addendum 233, §233.1](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-233-mathematics-before-occupancy.md#L40-L67). The enclosing One determines which joint expressions qualify for inclusion. The number of returns in a history and the number of occupations in a joint expression count different distinctions. The exclusion considered here concerns the latter.

**Definition 238.1 (Occupation spaces).** A mode is one alternative in a specified orthogonal resolution. Write $V_{abc}$ for the finite-dimensional complex space of admitted expressions with occupations $(a,b,c)$ of modes $A,B,C$. The zero space designates an unavailable record. All comparisons are made before restriction to a particular energy, total angular momentum or total spin.

Write $d_m$ for the dimension of the single-mode space at occupancy $m$. Dimension counts linearly independent coherent expressions in this representation. The native multiplicity at a boundary counts the realizations of an assigned class. Equality of these two counts is not assumed.

**Definition 238.2 (Separate composition).** Let the same function $d$ apply to all three modes and across total occupation numbers. Require

$$
\dim V_{abc}=d_a d_b d_c,\qquad d_0=d_1=1 .
\qquad (238.3)
$$

The first unit counts the empty expression. The second specifies the resolution of a complete mode. At one occupation there is no further independent alternative within that mode. No value has been given to $d_2$. The product in (238.3) concerns the comparison of available expressions. Their energies and measured populations may be correlated.

**Definition 238.3 (Capacity).** If the set of $m$ for which $d_m>0$ has a largest member, denote it by $p$. This is the capacity of one mode under the common comparison. A bound on the total number of electrons of one atom supplies no such bound across the family. A finite limit on resolution, as considered in [Addendum 185, §185.3](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L78-L102), also leaves the capacity of a particular mode to be established.

## 238.3. Common replacement and the reverse comparison

**Definition 238.4 (Single transfers).** On the direct sum of the occupation spaces let $X,Y$ be linear changes of one mark from $A$ to $B$ and from $B$ to $C$, respectively. Write $x,y$ for the changes in the reverse directions. Thus

$$
\begin{array}{ll}
X:V_{abc}\to V_{a-1,b+1,c},& x:V_{abc}\to V_{a+1,b-1,c},\\
Y:V_{abc}\to V_{a,b-1,c+1},& y:V_{abc}\to V_{a,b+1,c-1}.
\end{array}
\qquad (238.4)
$$

A negative subscript also designates the zero space. The rightmost transfer acts first. The reverse transfer need not undo the original transfer uniquely.

Consider first formal words on the three labels. A position specifies a place in a mathematical comparison. For each word, sum the words obtained by changing one eligible position, once for every such position.

**Proposition 238.1 (Returns on a word).** On the span of words of counts $(a,b,c)$ these sums satisfy

$$
\begin{aligned}
xX-Xx&=(a-b)I,& yY-Yy&=(b-c)I,\\
xY&=Yx,& yX&=Xy .
\end{aligned}
\qquad (238.5)
$$

**Proof.** In $xX$ and $Xx$ the changes at distinct positions correspond in pairs. Interchange the order of the two changes. The same words occur with the same coefficients and cancel on subtraction. At a single position $xX$ returns each $A$ once and $Xx$ returns each $B$ once. Their difference is $a-b$ copies of the initial word. The second difference follows by changing the labels. In $xY$ both changes leave $B$. In $yX$ both changes enter $B$. In neither case can both act at the same position. Interchanging the distinct positions proves both equalities. $\square$

**Corollary 238.1.1 (Passage to an admitted expression).** Let $\pi$ be a linear map of the word space onto the admitted expressions, respecting occupation counts. A transfer $T$ induces a well-defined transfer on these expressions precisely when $T(\ker\pi)\subseteq\ker\pi$.

**Proof.** The proposed value at $\pi f$ is $\pi(Tf)$. Two representatives give the same value precisely when the transfer of their difference has zero image. The identities pass to the image by applying $\pi$ to both sides. $\square$

In what follows we require (238.5) on the admitted spaces. This is the additional compatibility of the common replacement. The corollary gives a sufficient construction. The argument for capacity will use only (238.3)–(238.5).

## 238.4. The two return comparisons at a last occupancy

**Lemma 238.1 (An isolated mode).** For $m\geq1$,

$$
d_m\leq d_{m-1}.
\qquad (238.6)
$$

**Proof.** On $V_{m,0,0}$ the reverse change $x$ is unavailable. Hence $xX=mI$. If $Xv=0$, then $mv=0$ and $v=0$. The injection of $V_{m,0,0}$ into $V_{m-1,1,0}$ gives (238.6) by (238.3). $\square$

The nonnegative integers $d_m$ therefore begin with ones. If a zero occurs every subsequent entry is zero.

**Lemma 238.2 (The return table).** Suppose $p\geq1$ and $v\ne0$ belongs to $V_{p,1,0}$ with $xv=yv=0$. Put

$$
u=YXv,\qquad w=XYv,\qquad u,w\in V_{p-1,1,1}.
\qquad (238.7)
$$

The coefficients of $v$ in the four returns are

$$
G_p=
\begin{array}{c|cc}
 &u&w\\ \hline
xy&2(p-1)&p-1\\
yx&p-1&p
\end{array}.
\qquad (238.8)
$$

**Proof.** On the starting expression (238.5) gives $xXv=(p-1)v$ and $yYv=v$. Also $yXv=Xyv=0$ and $xYv=Yxv=0$. After $X$ the occupancies of $B,C$ differ by two. After $Y$ the occupancies of $A,B$ differ by $p$. Thus

$$
\begin{aligned}
yu&=2Xv,& yw&=XyYv=Xv,\\
xu&=YxXv=(p-1)Yv,& xw&=pYv .
\end{aligned}
\qquad (238.9)
$$

Applying $x$ to the first row and $y$ to the second gives (238.8). $\square$

**Corollary 238.2.1 (A required distinction).** If $p>1$, the two results in (238.7) are linearly independent.

**Proof.** A relation between $u$ and $w$ would hold between the two columns of $G_p$, since $v\ne0$. But

$$
\boxed{\det G_p=2p(p-1)-(p-1)^2=p^2-1.}
\qquad (238.10)
$$

The determinant is positive for $p>1$. $\square$

## 238.5. The two admissible occupation laws

**Theorem 238.1 (Finite capacity).** Under (238.3)–(238.5) the possible dimension sequences are exactly

$$
\begin{array}{ll}
\text{Binary occupancy}& d_0=d_1=1,\quad d_m=0\quad(m\geq2),\\
\text{Repeatable occupancy}& d_m=1\quad(m\geq0).
\end{array}
\qquad (238.11)
$$

In particular, if any occupation number is absent, the capacity is one.

**Proof.** By Lemma 238.1 it suffices to consider a last occupancy $p$. Separate composition gives $\dim V_{p,1,0}=1$. Choose a nonzero $v$ in this space. The change $x$ would enter $V_{p+1,0,0}$, which is zero. The change $y$ would remove an occupation from the empty third mode. Both hypotheses of Lemma 238.2 hold.

If $p>1$, Corollary 238.2.1 requires $\dim V_{p-1,1,1}\geq2$. On the other hand,

$$
\dim V_{p-1,1,1}=d_{p-1}d_1^2=1 .
\qquad (238.12)
$$

Consequently $p=1$. In the absence of a last occupancy, (238.6) gives the second sequence in (238.11).

For existence choose one basis vector for each admitted record. On the repeatable domain give a transfer with source and destination counts $a,b$ coefficient $a$. The two return products differ by $a(b+1)-b(a+1)=a-b$. The common-source products both equal $b(b-1)$ and the common-destination products both equal $ac$.

On the binary domain give the transfer coefficient $a(1-b)$. Each permitted change has coefficient one. The two return products differ by $a(1-b)-b(1-a)=a-b$. Both ways of removing two marks from $B$ give zero, as do both ways of adding two marks to $B$. This proves all four identities on the basis and hence on its span. $\square$

The proof at a proposed endpoint uses only the absence of $(p+1,0,0)$, the presence of $(p,1,0)$, the return identities on the indicated expressions and the upper bound of one at $(p-1,1,1)$. When two independent expressions can occur at that last record the contradiction no longer follows. For example, at $p=2$ the two columns are $(2,1)^{\mathsf T}$ and $(1,2)^{\mathsf T}$. A single independent expression at $(1,1,1)$ would make them proportional. The return test detects a distinction without specifying in advance what carries it. Section 238.8 identifies that distinction for the spatial orbitals in (238.1).

## 238.6. The necessity of the third mode

A ceiling imposed on the unrestricted count changes the return comparison. At $(p,1)$ with $p\geq2$, suppress every transfer into a full mode and otherwise retain the source count as its coefficient. The two return coefficients are $2p$ and zero. The required difference is $p-1$.

One can correct the coefficients for every two-mode comparison.

**Proposition 238.2 (Arbitrary capacity in two modes).** Let $p$ be a positive integer. Give each record $0\leq a,b\leq p$ one expression. Set $N=a+b$, $h=\max(0,N-p)$, and give a transfer from the first mode to the second coefficient

$$
t_p(a,b)=a-h=\min(a,p-b).
\qquad (238.13)
$$

The two-mode return identity holds on every admitted record.

**Proof.** The coefficient vanishes precisely when the source is empty or the destination is full. Since a transfer preserves $N$, the two return products have difference

$$
(a-h)(b+1-h)-(b-h)(a+1-h)=a-b .
\qquad (238.14)
$$

At either blocked end the corresponding product is zero. $\square$

**Proposition 238.3 (Failure of the common-source comparison).** For every $p\geq2$ the use of (238.13) separately on each pair of three modes fails $xY=Yx$.

**Proof.** Start at $(p-1,2,0)$. The two changes draw from the same second mode. For $xY$ the first coefficient is $t_p(2,0)=2$, followed by $t_p(1,p-1)=1$. For $Yx$ the first coefficient is $t_p(2,p-1)=1$, followed by $t_p(1,0)=1$. Both orders end at $(p,0,1)$. Their coefficients are two and one. $\square$

Thus every proposed finite capacity passes a suitable two-mode return test. The third mode permits the same source to be compared with two destinations. Theorem 238.1 excludes every intermediate finite capacity under the common comparison, independently of the specific choice (238.13). For a broader classification under unitary transformations of the modes see [6].

This question concerns the number of modes needed to test a proposed occupation law. The selection of the electronic law by a spin comparison requires only two modes.

## 238.7. The electronic comparison and the exchange sign

The ground level of neutral helium is assigned to $1s^2\,{}^1S_0$ [1]. Choose $A=1s\uparrow$ and $B=1s\downarrow$. In the nonrelativistic configuration description take as physical input a nonzero spin-singlet component with both entries in the same spatial orbital. With spin measured in units of $\hbar$, the raising operation on these modes is $x$. A spin singlet has zero raising response.

**Theorem 238.2 (Selection by a singlet).** Under (238.3), (238.4) and the first return identity in (238.5), suppose there is an $s\in V_{1,1,0}$ such that

$$
s\ne0,\qquad xs=0 .
\qquad (238.15)
$$

Then $d_m=0$ for all $m\geq2$.

**Proof.** If $d_2>0$, (238.6) gives $d_2=1$. The injection $X:V_{2,0,0}\to V_{1,1,0}$ is then onto because both dimensions equal one. For $Xv=s$, the return identity gives $0=xs=xXv=2v$. This contradicts $s\ne0$. Applying (238.6) proves the result for every higher occupancy. $\square$

A correlated ground state is permitted. Projection of both entries onto a fixed spatial orbital commutes with total spin. A nonzero projected singlet suffices. A single ground energy, a value $J=0$ or a singlet in two different orbitals would leave (238.15) unestablished. If the spectroscopic assignment itself presupposes exclusion, the argument establishes consistency with that assignment. Independent evidence would require establishing the projected singlet without invoking exclusion. Extending the result to the other electronic modes requires the same single-mode law throughout the family.

For a finite family of $g$ complete electronic modes extend (238.3) by requiring dimension $\prod_{i=1}^g d_{m_i}$ at the record $(m_1,\ldots,m_g)$. Under Theorem 238.2 a single repeated mode makes this product zero.

**Theorem 238.3 (Exchange of two entries).** Let $[W]$ denote the admitted expression of a word $W$ in complete modes. Suppose a word with a repeated mode has zero expression. Require that whenever $[W]=0$, the sum of the expressions obtained by changing one occurrence of $a$ to $b$ is also zero. For any words $P,Q,R$,

$$
[P\,b\,Q\,a\,R]=-[P\,a\,Q\,b\,R] .
\qquad (238.16)
$$

**Proof.** Start from $[P\,a\,Q\,a\,R]=0$. A change within $P,Q$ or $R$ leaves both indicated copies of $a$ in place. The only remaining contributions come from the two indicated positions. Their sum vanishes. $\square$

Corollary 238.1.1 supplies the preservation of zero when the transfers descend to the admitted expressions. The sign in (238.16) belongs to that linear representation. The counts of compatible realizations remain nonnegative.

## 238.8. The distinction retained by a second spatial occupation

Resolve one spatial orbital into the two spin modes. The dimensions at the three possible spatial occupancies are the coefficients of

$$
F_{\rm spatial}(z)=(1+z)^2=1+2z+z^2 .
\qquad (238.17)
$$

The coefficient of $z$ is two. Three singly occupied spatial orbitals admit eight spin assignments. At fixed spin projection $M_S=1/2$ there are three. The upper bound of one in (238.12) is no longer applicable. Lemma 238.2 still applies. In the initial record of (238.1), $x$ is blocked because $A$ is full and $y$ because $C$ is empty.

**Proposition 238.4 (Two different singlet comparisons).** In the conventional orthonormal representation, start with $A\uparrow,A\downarrow,B\uparrow$ occupied. Sum each spatial transfer over the two spin values, preserving the spin of the transferred entry. The two orders in (238.1) give, in spatial order $A,B,C$,

$$
\begin{aligned}
u&=\lvert\uparrow\downarrow\uparrow\rangle-\lvert\uparrow\uparrow\downarrow\rangle,\\
w&=\lvert\uparrow\downarrow\uparrow\rangle-\lvert\downarrow\uparrow\uparrow\rangle .
\end{aligned}
\qquad (238.18)
$$

**Proof.** Order the six modes first by orbital and then with up preceding down. In $Xv$ only $A\downarrow$ can move. Restoring the chosen order interchanges it with $B\uparrow$. Either of the two entries at $B$ may then move to $C$. The up entry crosses the down entry. The down entry crosses none. This gives the first row. If $Y$ acts first, $B\uparrow$ moves to $C$ and either entry at $A$ may move to $B$. Only the up entry crosses the other occupied mode. Equation (238.16) gives the second row. $\square$

The pair $B,C$ is in a singlet in $u$. The pair $A,B$ is in a singlet in $w$. With reverse transfers given by adjoints, the return table is their Gram matrix.

$$
G_2=\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
\frac{|\langle u,w\rangle|^2}{\|u\|^2\|w\|^2}=\frac14 .
\qquad (238.19)
$$

![Two normalized spin expressions and the probabilities for the same singlet test](figures/238-singlets.png)

*Figure 238.2. In the plane of the normalized expressions, the projection of the second onto the first has length $1/2$. The same test for a singlet at $B,C$ gives probabilities $1$ and $1/4$, respectively.*

The probability difference follows because at the fixed projection $M_S=1/2$ a $B,C$ singlet leaves $A$ up. The singlet comparison therefore projects onto the line of $u$.

## 238.9. Atomic terms at fixed angular order

For $g$ independent complete modes the number of configurations with $k$ occupations is

$$
W_g(k)=[z^k](1+z)^g=\binom gk .
\qquad (238.20)
$$

Here $W_g(k)$ counts the basis selections admitted by the specified occupation comparison. Each $p$ subshell supplies three angular alternatives and two spin readings per alternative. The use of $p$ as a spectroscopic letter in this section is independent of the capacity parameter in (238.8).

**Proposition 238.5 (Two radial assignments of the same angular order).** The $2p\,3p$ configuration admits 36 magnetic substates. The $2p^2$ configuration admits 15. In $LS$ coupling the latter has the three terms $\vphantom{S}^1S,{}^1D,{}^3P$.

**Proof.** Distinct radial subshells permit six choices in each. With a common subshell the number is $\binom62=15$. To determine the terms, resolve the nine ordered angular products of two vectors into their trace, symmetric traceless part and alternating part. Their dimensions are $1,5,3$, respectively, and the corresponding angular orders are $L=0,2,1$. The five symmetric traceless components have the angular form of [Addendum 236, §236.3](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-236-the-angular-form-of-an-atomic-orbital.md#L67-L103), although both occupied orbitals are of order one.

For the same radial assignment the radial product is symmetric. The six symmetric angular expressions must be paired with the alternating spin singlet. The three alternating angular expressions must be paired with the three symmetric spin triplet components. For distinct radial assignments both radial exchange signs are available, so both spin choices occur at each angular order. $\square$

In the usual notation $\vphantom{L}^{2S+1}L$, each term contributes $(2S+1)(2L+1)$ magnetic substates [2]. The counts are compared below with the term assignments of neutral helium, carbon and nitrogen [1,3,4]. Closed spectator shells are omitted.

| Atom | Active configuration | Terms | Substates |
|:---|:---|:---|:---|
| He | $1s^2$ | $\vphantom{S}^1S$ | $1$ |
| He | $1s\,2s$ | $\vphantom{S}^1S,\ {}^3S$ | $4$ |
| C | $2p\,3p$ | $\vphantom{S}^1S,\ {}^3S,\ {}^1P,\ {}^3P,\ {}^1D,\ {}^3D$ | $36$ |
| C | $2p^2$ | $\vphantom{S}^1S,\ {}^1D,\ {}^3P$ | $15$ |
| N | $2p^3$ | $\vphantom{S}^4S^\circ,\ {}^2D^\circ,\ {}^2P^\circ$ | $20$ |

The count in the last column includes the projections of each term. A list of energy levels or observed spectral lines counts a different distinction.

## 238.10. Three occupations of one subshell

**Proposition 238.6 (The three terms of $2p^3$).** The binary selection of three of the six $p$ modes gives the projections of one quartet $S$, one doublet $D$ and one doublet $P$, all of odd parity.

**Proof.** There are $\binom63=20$ selections. Each single orbital has $m_\ell=-1,0,1$ and each spin has $m_s=\pm1/2$. The only selection at $M_S=3/2$ takes all three up modes. Its orbital projection is zero. At $M_S=1/2$ the two up modes give sums $-1,0,1$ once each. Adding the down mode gives the following counts.

$$
\begin{array}{c|ccccc}
 &M_L=-2&-1&0&1&2\\ \hline
M_S=3/2&0&0&1&0&0\\
M_S=1/2&1&2&3&2&1\\
\text{After removal of the quartet}&1&2&2&2&1
\end{array}
\qquad (238.21)
$$

The first row requires $S=3/2,L=0$. Its contribution at $M_S=1/2$ removes one entry at zero. In the remaining row, taking one entry at each projection from $-2$ to $2$ leaves one at each projection from $-1$ to $1$. These are the doublets $D$ and $P$. Reversing the spins gives the negative projections. The product of the three odd one-orbital parities is odd. The total is $4+10+6=20$. $\square$

More generally, let $\mu(m,s)$ be the number of selections at projection $(M_L,M_S)=(m,s)$. For nonnegative projections each copy of a term of orders $L,S$ contributes one throughout the rectangle $0\leq m\leq L$, $0\leq s\leq S$ on the allowed projection lattice. Taking the difference in each direction gives its multiplicity

$$
c(L,S)=\mu(L,S)-\mu(L+1,S)-\mu(L,S+1)+\mu(L+1,S+1).
\qquad (238.22)
$$

Thus agreement at every projection determines every term multiplicity in the table. Agreement of the totals alone would leave those multiplicities undetermined.

**Corollary 238.6.1 (Capacity of the ideal shell).** Under the spatial classification of [Addendum 148, (148.29)](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-148-bound-closure-across-gravitational-and-quantum-reads.md#L795-L806) the spin-resolved capacity of the shell of principal label $n$ is

$$
g_n=\sum_{\ell=0}^{n-1}2(2\ell+1)=2n^2 .
\qquad (238.23)
$$

**Proof.** Each of the $n^2$ spatial alternatives admits two spin modes. Each complete mode admits one occupation and separate composition admits their joint occupation. $\square$

The same numerical form occurs in [Addendum 237, §237.3](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-237-the-radial-form-of-an-atomic-orbital.md#L79-L111). There $2j^2$ counts incidences at a radial level of a single expression. Here $2n^2$ counts the available complete modes of a shell. The count of incidences does not supply the spin factor.

## 238.11. The area retained by the joint comparison

**Proposition 238.7 (Area of the alternating comparison).** For two complex one-electron expressions $f,g$ with coordinates in an orthonormal basis, the coefficient for a choice $i<j$ in their alternating product is $f_i g_j-f_j g_i$. With the basis selections of (238.20) orthonormal, its squared norm is

$$
\begin{aligned}
\|f\wedge g\|^2
&=\sum_{i<j}|f_i g_j-f_j g_i|^2\\
&=\|f\|^2\|g\|^2-|\langle f,g\rangle|^2 .
\end{aligned}
\qquad (238.24)
$$

**Proof.** Double the sum and include both orders. The diagonal terms vanish. The two squared products sum to $2\|f\|^2\|g\|^2$ and the two cross terms to $-2|\langle f,g\rangle|^2$. $\square$

Proportional expressions give zero area. The same normalized spatial function with orthogonal spin assignments gives unit area. In (238.19) the two unnormalized three-electron expressions have squared area $4-1=3$. With each normalized to one it is $3/4$. This area measures the distinction lost on retaining only the three spatial occupations. It assigns no radius to an orbital.

[Addendum 204, (204.27)](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L386-L415) obtains a Gram area for two parts of a single comparison. [Addendum 207, (207.19)](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-207-occupancy-before-observation.md#L302-L313) expresses a deficit as a sum of squared minors formed from the square roots of two lists of counts. Equation (238.24) applies the same identity to two complete complex alternatives. The enclosing comparison determines which alternatives can be distinguished before this area is evaluated. Its magnitude alone cannot select the sign in (238.16).

## 238.12. Conclusion

[Part III, §5.11](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/canon/part-iii.md#L2221-L2235) identifies exclusion once binary admissibility is given. Theorem 238.1 determines when every finite positive capacity reduces to that domain. Under the two return identities and their common application to a third mode, a larger finite capacity would require two independent expressions where separate composition permits only one.

A spatial orbital can retain exactly the kind of distinction that this test requires. Two routes to one occupation in each spatial orbital leave different singlet pairs. Resolving spin makes this difference readable. A common spatial assignment can therefore recur twice in one configuration while the complete electronic assignment occurs at most once.

The occupation law remains conditional on the composition and transfer comparisons. Recursive replacement alone admits both catalogues in (238.2). The helium assignment selects the electronic case. The general connection of rotation to exchange identified in [Addendum 129, §12](https://github.com/r2dscience/r2d-canon-publication/blob/827f539d96677545be24dea4a14f1ffa2d7da866/addenda/addendum-129-spinorial-sign-reversal-as-boundary-relative-closure.md#L693-L722) requires further physical conditions [5]. The occupation count also leaves the radial profiles, screening and energy differences of interacting atoms to a further comparison.

## References

[1] NIST, [Energy Levels of Neutral Helium](https://physics.nist.gov/PhysRefData/Handbook/Tables/heliumtable5.htm), *Handbook of Basic Atomic Spectroscopic Data*.

[2] NIST, [Allowed Terms of Levels for Equivalent Electrons](https://physics.nist.gov/Pubs/AtSpec/node08.html), *Atomic Spectroscopy*, §8.

[3] NIST, [Energy Levels of Neutral Carbon](https://physics.nist.gov/PhysRefData/Handbook/Tables/carbontable5.htm), *Handbook of Basic Atomic Spectroscopic Data*.

[4] NIST, [Energy Levels of Neutral Nitrogen](https://physics.nist.gov/PhysRefData/Handbook/Tables/nitrogentable5.htm), *Handbook of Basic Atomic Spectroscopic Data*.

[5] W. Pauli, [The Connection Between Spin and Statistics](https://doi.org/10.1103/PhysRev.58.716), *Physical Review* **58**, 716–722 (1940).

[6] N. Medina Sánchez and B. Dakić, [Reconstruction of Quantum Particle Statistics: Bosons, Fermions, and Transtatistics](https://doi.org/10.22331/q-2024-09-12-1473), *Quantum* **8**, 1473 (2024). The authors classify statistics under unitary mode transformations and local phase transformations. The finite obstruction in (238.10) uses the indicated transfer comparisons.

## Formal verification

The accompanying Lean 4.19.0 project contains 77 named theorems in eight modules. The source index gives the declarations, locations and dependencies.

| Result | Lean modules |
|:---|:---|
| The two catalogues (238.2), summed changes on arbitrary words and the coefficient identities (238.5) | Words |
| Isolated-mode injection and all four entries of (238.8) | Returns |
| Determinant, endpoint constraint and arithmetic classification | TransferCount |
| Proportionality, finite capacity and the singlet criterion extended to finite records under separate composition | Rank |
| Both occupation laws, two-mode coefficients, blocked transfers and failure of the common-source identity | Models |
| Preservation of zero and the exchange sign in arbitrary surrounding words | Exchange |
| Spin-preserving routes, Gram matrix, squared area and overlap with denominators cleared | Spin |
| All five configuration counts, the full projection multiplicities, the two nitrogen rows and (238.23) for every $n$ | Atoms |

The formalization uses the tests for existence and proportionality implied by (238.3). The realization of those tests in complex vector spaces, the identification of the spin operations, the spectroscopic assignments and the physical interpretation of the probabilities are supplied in the text. Independent calculations reproduce the example counts and the two returns with up to sixteen internal alternatives per spatial mode.
