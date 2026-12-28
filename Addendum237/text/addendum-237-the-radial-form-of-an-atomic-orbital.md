---
r2d_id: "addendum-237"
title: "R²D Addendum 237 — The Radial Form of an Atomic Orbital"
subtitle: "Radial nodes, the inverse count and the common length of a hydrogenic shell"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 237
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

In the ideal hydrogen atom the radial probability of the $2s$ state vanishes at $2a$. The $2p$ state has no positive radial node. Both give $4a$ for the reciprocal of the mean inverse radius. We construct a comparison in which one enclosing count determines a common length for every angular order of a shell. We first permit the two complementary contributions to have different rules of replacement. A common directional total, separate replacement and the loss of one second-order distinction at the preceding level determine the weights of the individual changes. A finite stationary distribution on the unbounded levels selects the sign of the directional bias. Reading the same comparison in the incidence measure gives an inverse-count term. We obtain the radial polynomials, their hydrogenic limit and the length $an^2$. A second construction preserves the ground profile and changes the first radial node. We identify the additional condition under which the radial change of an $s$ expression supplies the $p$ expression of the same shell.

## 237.1. Two radial forms of the same shell

Let $a$ be the ground-state length of an ideal nonrelativistic one-electron atom, with nuclear charge incorporated in the length. Write $r$ for the radial coordinate. With angular functions of unit norm, the probability in an interval $dr$ is $r^2|R_{n\ell}(r)|^2\,dr$. For the second shell the conventional radial amplitudes are, up to normalization [1],

$$
R_{20}(r)\propto (1-r/(2a))e^{-r/(2a)},\qquad
R_{21}(r)\propto (r/a)e^{-r/(2a)} .
\qquad (237.1)
$$

At the node of the first amplitude the second is nonzero. The radial probabilities have different maxima. Nevertheless both give the same length in the following comparison.

**Definition 237.1 (Reciprocal mean length).** For a nonzero radial amplitude with finite positive integrals define

$$
\mathcal L[R]=
\frac{\int_0^\infty r^2|R(r)|^2\,dr}{\int_0^\infty r|R(r)|^2\,dr}
=\langle r^{-1}\rangle^{-1}.
\qquad (237.2)
$$

With $x=r/a$, the dimensionless numerator and denominator for $2s$ in (237.1) are $2$ and $1/2$. For $2p$ they are $24$ and $6$. Both ratios give $\mathcal L=4a$. The change in radial form is considerable even at a fixed value of this length.

[Addendum 148, §148.10](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-148-bound-closure-across-gravitational-and-quantum-reads.md#L747-L844) assigns to a square of $n^2$ alternatives the angular orders $\ell=0,\ldots,n-1$, their $2\ell+1$ oriented classes and the remaining count $k=n-\ell-1$. The physical assignment reads $k$ as the number of radial nodes. [Addendum 159, §159.9](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-159-bound-closure-compatibility-occurs-before-physical-coupling.md#L401-L437) gives the calibrated scale $a_n=an^2$. The position of a node and the particular mean by which the scale can be recovered remain to be determined.

## 237.2. Two complementary contributions

Let an enclosing comparison admit the $j=s+1$ divisions $(b,c)$ of $s$ marks between two contributions, $b+c=s$. A single change adds one mark to one contribution or removes one of the marks present. We shall call these an extension and a removal. They are comparisons between counts. A time ordering of electron positions has not been assigned.

The number $j$ varies within a single radial expression. It is distinct from the principal shell label $n$. The first three levels have one, two and three divisions, respectively.

**Definition 237.2 (Separate weights).** An extension of the first contribution has total weight $u_1(b)$ and an extension of the second has weight $u_2(c)$. Write $d_1(b),d_2(c)$ for the corresponding removal weights. All weights are positive except $d_1(0)=d_2(0)=0$. These are weights before division by the number of available changes. The definition requires the weight for changing one contribution to be independent of the other contribution.

Require each of the two totals

$$
u_1(b)+u_2(c),\qquad d_1(b)+d_2(c)
\qquad (237.3)
$$

to be independent of the division at fixed $s$. This is the continuation test of [Addendum 186, §186.2](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L77-L104) when the next level and the total weight reaching it are retained. Separate weighting is a further condition, in the sense of the distinction examined in [Addendum 204, §§3–6](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-204-when-can-the-ones-be-replaced-separately.md#L86-L215).

**Lemma 237.1 (Common increments).** Under Definition 237.2 the totals in (237.3) depend only on $s$ precisely when

$$
u_i(t)=A_i+Bt,\qquad d_i(t)=\beta t .
\qquad (237.4)
$$

**Proof.** Compare the divisions $(b+1,c)$ and $(b,c+1)$. Equality of the extension totals gives $u_1(b+1)-u_1(b)=u_2(c+1)-u_2(c)$ for every $b,c$. Both increments are therefore constant and equal. Applying the same argument to removals and using their values at zero gives (237.4). Substitution proves the converse. $\square$

## 237.3. The first comparison of two marks

The order-two contrast of (236.13) can be written $(1-q)^2-2[2q(1-q)]+q^2$. It gives a like pair weight one and an unlike pair weight minus two. On the divisions $(0,2),(1,1),(2,0)$ this gives the column $(1,-2,1)^{\mathsf T}$. No pair can be selected at the preceding level. Require that extension from either one-mark division give zero when read against the new contrast.

**Theorem 237.1 (The common rule of replacement).** Among the weights of Lemma 237.1 the preceding requirement holds precisely for

$$
u_i(t)=\alpha(t+1),\qquad d_i(t)=\beta t,\qquad \alpha,\beta>0 .
\qquad (237.5)
$$

**Proof.** The rows for extension from $(0,1)$ and $(1,0)$ give the two equations

$$
\begin{pmatrix}A_2+B&A_1&0\\0&A_2&A_1+B\end{pmatrix}
\begin{pmatrix}1\\-2\\1\end{pmatrix}
=\begin{pmatrix}0\\0\end{pmatrix}.
\qquad (237.6)
$$

Subtracting gives $3(A_2-A_1)=0$. Either equation then gives $B=A_1=A_2$. Write this common positive number as $\alpha$. Conversely (237.5) gives zero in both rows. $\square$

For example $u_i(t)=2+t$ and $d_i(t)=3t$ give common totals for every $s$. Both rows of (237.6) then give $-1$. A common total alone leaves open whether the order-two comparison can be read one level below.

In (237.5) the unweighted numbers of extensions and removals from any division are $j+1$ and $j-1$. Each division admits $2j$ incidences. The $j$ divisions admit $2j^2$ incidences. Their relative directional excess is

$$
\frac{(j+1)-(j-1)}{(j+1)+(j-1)}=\frac1j .
\qquad (237.7)
$$

The square count and its reciprocal linear scale have been obtained before introducing a radial ruler.

## 237.4. A finite stationary weight on the unbounded levels

For a function $f$ of the division, let $S_+$ and $S_-$ sum the values at the next and preceding levels with the multiplicities in (237.5) before multiplication by $\alpha,\beta$. Thus

$$
\begin{aligned}
S_+f(b,c)&=(b+1)f(b+1,c)+(c+1)f(b,c+1),\\
S_-f(b,c)&=b f(b-1,c)+c f(b,c-1).
\end{aligned}
\qquad (237.8)
$$

Terms of weight zero are omitted. Put $P=(S_++S_-)/(2j)$. For the weighted comparison subtract the present value once for each proposed change and use the same incidence denominator,

$$
Lf=\frac{\alpha S_+f+\beta S_-f-
 [\alpha(j+1)+\beta(j-1)]f}{2j}.
\qquad (237.9)
$$

In particular $L1=0$. Equivalently one may compare a single trial by $I+L/C$ with one $C\geq\max(\alpha,\beta)$ at every level. The unit of comparison counts every available incidence. Division by the total weight of accepted changes would supply another unit.

**Theorem 237.2 (Bound comparison).** For the unbounded family $j\geq1$ a stationary probability for (237.9) exists precisely when $\alpha<\beta$. Put $z=\alpha/\beta$. An unnormalized stationary weight per division is

$$
\mu_j=2jz^{j-1},\qquad
\sum_{j\geq1}j\mu_j=\frac{2(1+z)}{(1-z)^3}\quad(0<z<1).
\qquad (237.10)
$$

**Proof.** Each edge has the same unweighted multiplicity from either end. The identity $\mu_j\alpha/(2j)=\mu_{j+1}\beta/[2(j+1)]$ gives balance on each edge. Differentiation of the geometric series gives the sum. Conversely let $m_j$ denote the total stationary probability at level $j$. Balancing the two directions across the cut between $j$ and $j+1$ gives $m_{j+1}/m_j=z(j+1)^2/j^2$. All levels communicate. The resulting positive masses are summable precisely for $z<1$. $\square$

**Corollary 237.2.1 (The inverse count).** Let $D$ multiply the reading at level $j$ by $z^{(j-1)/2}$. In the original measure of $2j$ incidences per division,

$$
\frac{DLD^{-1}+(\alpha+\beta)I/2}{\sqrt{\alpha\beta}}
=P+\frac{g}{j}I,\qquad
g=\frac{\beta-\alpha}{2\sqrt{\alpha\beta}}>0 .
\qquad (237.11)
$$

**Proof.** Multiplication by $D$ preserves the norm when the measure is changed from $\mu_j$ to $2j$. The extension coefficient becomes $\alpha/\sqrt z$ and the removal coefficient $\beta\sqrt z$. Each equals $\sqrt{\alpha\beta}$. The diagonal term in (237.9) is $-(\alpha+\beta)/2+(\beta-\alpha)/(2j)$. $\square$

The stationary comparison has zero net flow on each edge. Its directional weights differ. The condition on their order uses the unbounded set of levels. A finite upper cut would change the condition.

## 237.5. The angular orders of the same comparison

Define the contrast of order $\ell$ on a division by

$$
H_\ell(b,c)=\sum_{i=0}^{\ell}(-1)^i
\binom\ell i\binom b i\binom c{\ell-i}.
\qquad (237.12)
$$

For $s<\ell$ it vanishes. At $s=\ell$ its value is $(-1)^b\binom\ell b$. When $s$ increases with $b/s\to q$, division by $\binom s\ell$ gives the limit $\sum_i(-1)^i\binom\ell i^2q^i(1-q)^{\ell-i}=P_\ell(1-2q)$ of (236.13).

**Theorem 237.3 (Separation by the count of marks).** For $s\geq\ell$,

$$
S_-H_\ell=(s-\ell)H_\ell,\qquad
S_+H_\ell=(s+\ell+2)H_\ell .
\qquad (237.13)
$$

At $s=\ell-1$ the extension sum is zero. The action of $P$ on $H_\ell f_j$ is $H_\ell(P_\ell f)_j$, where the subscript on the operator indicates restriction to the specified angular order,

$$
(P_\ell f)_j=\frac{(j+\ell+1)f_{j+1}+(j-\ell-1)f_{j-1}}{2j},
\qquad j\geq\ell+1 .
\qquad (237.14)
$$

**Proof.** Each selected $\ell$-subset survives removal of any of its $s-\ell$ unselected marks. At the preceding level the two terms of the extension sum cancel by $(b+1)\binom\ell{b+1}=(\ell-b)\binom\ell b$. For the second equality in (237.13) expand (237.8) to obtain $S_+S_--S_-S_+=2(s+1)I$. If $S_+H_\ell=(s+\ell+1)H_\ell$ on level $s-1$, then on level $s$,

$$
(s+1-\ell)S_+H_\ell
=\big[(s-\ell)(s+\ell+1)+2(s+1)\big]H_\ell .
$$

The bracket equals $(s+1-\ell)(s+\ell+2)$. At $s=\ell$ the second term in the commutator is zero, which starts the induction. For $\ell=0$ the same assertion follows from the row sums. The radial factor is common within a level. Taking it outside each sum gives (237.14). $\square$

The construction uses one polar reference. The identification of rotated copies with a common radial form uses the rotational symmetry of the ideal one-electron comparison.

## 237.6. The admissible radial responses

Consider a nonzero solution of $(P_\ell+g/j)f=\Lambda f$ of finite incidence norm on the branch $\Lambda>1$. The norm condition is

$$
\sum_{j=\ell+1}^\infty 2j\sum_{b+c=j-1}\big|H_\ell(b,c)f_j\big|^2<\infty .
$$

Write $\Lambda=\cosh\eta$ with $\eta>0$. Put $t=j-\ell-1$, $d=2\ell+2$ and $F_t=f_{t+\ell+1}$. Then

$$
(t+d)F_{t+1}+t F_{t-1}
=[2\Lambda(t+d/2)-2g]F_t .
\qquad (237.15)
$$

The lower term is absent at $t=0$.

**Theorem 237.4 (Bound responses).** The admissible values on this branch are

$$
n=k+\ell+1,\qquad n\sinh\eta_n=g,\qquad
\Lambda_n=\sqrt{1+g^2/n^2},\qquad k=0,1,\ldots .
\qquad (237.16)
$$

For each such value the radial factor is unique up to an overall multiple.

**Proof.** The recurrence determines every $F_t$ from $F_0$. At one endpoint of level $s$ the nonzero contrast has magnitude $\binom s\ell$. Finite incidence norm therefore bounds $F_t$. The series

$$
G(v)=\sum_{t\geq0}\binom{t+d-1}{t}F_t v^t
$$

is analytic for $|v|<1$. Multiply (237.15) by the binomial factor and $v^t$ and sum. The resulting equation and its solution near zero are

$$
\begin{aligned}
(1-2\Lambda v+v^2)G'+(dv-d\Lambda+2g)G&=0,\\
G(v)&=F_0(1-e^\eta v)^k(1-e^{-\eta}v)^{-k-d},
\end{aligned}
\qquad (237.17)
$$

where $k=g/\sinh\eta-d/2$. The second factor is finite and nonzero at $v=e^{-\eta}$. Analyticity there requires $k$ to be a nonnegative integer. Conversely the resulting expression is analytic in a disk of radius greater than one. Its coefficients decay exponentially, whereas the count of divisions, incidence weight and fixed-order contrasts grow at most polynomially. The solution has finite norm. Substitution gives (237.16). $\square$

For a fixed $n$ there is one radial factor for each $\ell=0,\ldots,n-1$. With the $2\ell+1$ angular classes of Addendum 236 this gives $\sum_{\ell=0}^{n-1}(2\ell+1)=n^2$ spatial states. Spin is excluded. The count $2j^2$ in §237.3 concerns changes at one level of a state. The count $n^2$ concerns the different states with one response.

## 237.7. A finite polynomial for each radial order

Set $z_n=e^{-2\eta_n}$. On writing $F_t=F_0e^{-\eta_n t}M_t$, equation (237.15) becomes

$$
z_n(t+d)(M_{t+1}-M_t)+t(M_{t-1}-M_t)=(z_n-1)kM_t .
\qquad (237.18)
$$

**Proposition 237.1 (Finite solution).** The solution with $M_0=1$ is

$$
M_t=\sum_{i=0}^k
\frac{\binom ki\binom ti}{\binom{d+i-1}i}
(1-z_n^{-1})^i .
\qquad (237.19)
$$

**Proof.** Write $B_i(t)=\binom ti$, $B_{-1}=0$. Denote the operator on the left of (237.18) by $\mathcal D$. Pascal's identity and the count of a distinguished position give

$$
\mathcal D B_i=(z_n-1)iB_i+z_n(d+i-1)B_{i-1}.
\qquad (237.20)
$$

In a sum $\sum_i c_iB_i$, the coefficients at consecutive orders must therefore satisfy

$$
z_n(d+i)c_{i+1}=(z_n-1)(k-i)c_i .
\qquad (237.21)
$$

The coefficients in (237.19) satisfy this relation, $c_0=1$ and $c_{k+1}=0$. Collection of the terms in (237.20) proves (237.18), including the endpoint. Uniqueness follows from Theorem 237.4. $\square$

For a rational $z_n=p/q$, clearing the denominators in (237.21) permits a proof with signed whole counts. With $s'=p-q$, one such coefficient list is

$$
a_i=p^{k-i}(s')^i
\prod_{u=0}^{i-1}(k-u)
\prod_{u=i}^{k-1}(d+u),\qquad 0\leq i\leq k.
\qquad (237.22)
$$

Dividing by $a_0$ gives $c_i$. The same recursion at $p=1,s'=-1$, now read in the basis $X^i/i!$, supplies the continuous polynomial below.

## 237.8. The radial ruler and the positions of the nodes

Use a common length $\delta$ per level and hold $a$ fixed. We assign

$$
r=\delta j,\qquad g=\delta/a,\qquad X=\frac{2r}{na}.
\qquad (237.23)
$$

Thus the ratio of the two directional weights varies with the chosen resolution. The absolute length $a$ is supplied by the bound-state calibration of Addendum 159. It is the same for every member of the family.

**Theorem 237.5 (Radial form).** In the limit $\delta\to0$ with $\delta j\to r>0$ and fixed $n,\ell$, the regular radial amplitude, normalized in $r^2\,dr$, is, up to a constant phase,

$$
R_{n\ell}(r)=
\left(\frac{2}{na}\right)^{3/2}
\sqrt{\frac{k!}{2n(n+\ell)!}}\,
X^\ell e^{-X/2}L_k^{\,2\ell+1}(X).
\qquad (237.24)
$$

**Proof.** From (237.16), $\eta_n=\operatorname{arsinh}(\delta/(na))$. Hence $2t\eta_n\to X$, and for each fixed $i$,

$$
\binom ti(1-e^{2\eta_n})^i\longrightarrow \frac{(-X)^i}{i!}.
$$

The finite sum in (237.19) tends to $L_k^{d-1}(X)/L_k^{d-1}(0)$ by the elementary Laguerre expansion [2]. This is the Meixner limit [3]. The exponential tends to $e^{-X/2}$. In (237.12), $\ell!\,\delta^\ell H_\ell$ tends to $r^\ell P_\ell(1-2q)$ for $b/s\to q$. Taking the angular factor separately leaves $r^\ell$ in the radial amplitude. The calculation first establishes the shape up to scale. Normalization of that limit follows from the two integrals in §237.9. $\square$

The polynomial is orthogonal to all lower degrees in the positive weight $X^{d-1}e^{-X}\,dX$. If it had fewer than $k$ sign changes on $(0,\infty)$, multiplication by the factors at those changes would give a product of one sign with nonzero integral, contradicting orthogonality. It therefore has precisely $k$ simple positive zeros.

| State | $k$ | Polynomial factor up to scale | Positive nodes $r/a$ |
|:---|:---:|:---|:---|
| $1s$ | $0$ | $1$ | None |
| $2s$ | $1$ | $2-X$ | $2$ |
| $2p$ | $0$ | $1$ | None |
| $3s$ | $2$ | $X^2-6X+6$ | $3(3\pm\sqrt3)/2$ |
| $3p$ | $1$ | $4-X$ | $6$ |
| $3d$ | $0$ | $1$ | None |

Here $X$ has the shell-dependent value in (237.23). The table excludes the zero at the origin for positive angular order.

## 237.9. One length for all angular orders

**Theorem 237.6 (Common shell length).** Every member of the shell of principal label $n$ in (237.24) gives

$$
\boxed{\mathcal L[R_{n\ell}]=an^2.}
\qquad (237.25)
$$

**Proof.** Put $Q_k=(-1)^k k! L_k^{d-1}$, a monic polynomial. The Rodrigues formula and $k$ integrations by parts give the moments

$$
\begin{aligned}
J_m&=\int_0^\infty X^{m+d-1}e^{-X} Q_k(X)\,dX\\
&=m^{\underline k}(m+d-1)! .
\end{aligned}
\qquad (237.26)
$$

The falling product $m^{\underline k}$ is zero for $m<k$. Indeed the differentiated expression in the Rodrigues formula is $X^{k+d-1}e^{-X}$. Its boundary terms vanish at both ends. The remaining derivative of $X^m$ gives the falling product.

Let $I_i=\int_0^\infty X^{d-1+i}e^{-X}Q_k^2\,dX$ for $i=0,1$. Monicity gives $I_0=J_k=k!(k+d-1)!$. The coefficient below the leading term of $Q_k$ is $-k(k+d-1)$ for $k>0$. All lower terms disappear in $I_1$. Thus

$$
\frac{I_1}{I_0}
=(k+1)(k+d)-k(k+d-1)=2k+d=2n .
\qquad (237.27)
$$

For $k=0$ the same equality follows from $J_1/J_0=d$. Dividing $I_1$ by $(k!)^2$ gives the squared Laguerre integral $2n(n+\ell)!/k!$ used in (237.24). Finally (237.2) gives $(na/2)I_1/I_0=an^2$. $\square$

![Radial probabilities of the hydrogenic second shell and the cumulative inverse-radius comparison](figures/237-shell.png)

*Figure 237.1. The two normalized radial probabilities differ. The cumulative contributions to the mean inverse radius approach the same value $1/(4a)$. The vertical mark at $2a$ locates the positive node of $2s$.*

For $\ell=n-1$ the nodeless density is proportional to $r^{2n}e^{-2r/(na)}$. It attains its maximum at $an^2$. For other angular orders (237.25) continues to hold even when there are several maxima. The reciprocal mean supplies a reading of the enclosing length without assigning a common distance to individual occurrences.

## 237.10. A common ground profile with a different node

The separate weights in Definition 237.2 can be tested by changing the multiplicity of an entire link. Multiply every weight for passing between levels $j$ and $j+1$, in either direction, by $h_j>0$. All cancellations on that link survive. Both sides of the stationary balance in §237.4 acquire the same factor. The stationary profile is unchanged. The number assigned to changing one contribution may now depend on the other contribution.

**Proposition 237.2 (Displacement at unchanged stationary weight).** For $0<\alpha<\beta$ and the modified comparison $L_h$, choose $h_j=j+\beta/(\alpha+\beta)$. Then the first-degree function $1-j/\bar j$ is an eigenfunction in the angular order zero, where

$$
\bar j=\frac{\alpha^2+4\alpha\beta+\beta^2}{\beta^2-\alpha^2}.
\qquad (237.28)
$$

**Proof.** Acting on the count itself gives

$$
L_h j=\frac{\alpha(j+1)h_j-\beta(j-1)h_{j-1}}{2j}
=-\frac{\beta-\alpha}{2}(j-\bar j).
$$

Since $L_h1=0$, the assertion follows. The stationary norm is finite by the geometric bound in (237.10). $\square$

The weights $h_j$ are unbounded. Here we use the difference operator directly. No finite constant $C$ makes $I+L_h/C$ a single trial at every level.

Under (237.23), $\delta\bar j/a=g\bar j\to3/2$. The same transformation $D$ supplies the ground amplitude. The alternative one-node form therefore tends, up to scale, to $(1-2r/(3a))e^{-r/a}$. Its positive zero is at $3a/2$. The zero of $2s$ in (237.1) is at $2a$. The models share a ground state and a count of positive nodes. Their responses at higher orders may differ.

## 237.11. The change of a radial expression

There is a further test which directly compares two expressions of the same shell. For the two amplitudes in (237.1), with $R_{10}\propto e^{-r/a}$, one obtains

$$
R_{21}\ \propto\ R_{10}\frac{d}{dr}
\left(\frac{R_{20}}{R_{10}}\right).
\qquad (237.29)
$$

The derivative is taken relative to the ground expression. For the related hydrogenic raising operator see [4]. A directional derivative of a radial function along the polar reference has angular factor $\cos\theta$, the first contrast of Addendum 236. We examine when the same directional change can carry the response of the original expression.

Allow an arbitrary positive smooth ground amplitude $\rho(r)$ and a positive smooth comparison weight $h(r)$ on $r>0$. Put $w=r^2\rho^2$ and write the physical amplitude as $\rho f$. On the link from $j$ to $j+1$ give the forward and reverse incidences respective factors $h_{j+1/2}\rho_{j+1}/\rho_j$ and $h_{j+1/2}\rho_j/\rho_{j+1}$, where $\rho_j=\rho(\delta j)$ and $h_{j+1/2}=h(\delta(j+1/2))$. The stationary weight per division is $2j\rho_j^2$.

For this choice, the continuous reading of $-2L/\delta^2$ on $H_\ell j^{-\ell}f(\delta j)$ after removal of the common factor $H_\ell j^{-\ell}$ is

$$
\mathcal A_\ell f=-\frac1w(wh f')'
+\frac{\ell(\ell+1)}{r^2}hf .
\qquad (237.30)
$$

Indeed the two neighboring coefficients in (237.14), with the powers of $j$ included and the factor $1/2$ removed, satisfy

$$
\left(1\pm\frac{\ell+1}{j}\right)(1\pm1/j)^{-\ell}
=1\pm\frac1j-\frac{\ell(\ell+1)}{2j^2}+O(j^{-3}).
$$

At fixed $r>0$ the two link factors are $h\pm\delta(h'/2+h\rho'/\rho)+O(\delta^2)$. In the difference from the present value, the first two derivatives give $-hf''-(h'+2h/r+2h\rho'/\rho)f'$. The remaining term is the angular term of (237.30).

**Theorem 237.7 (Preservation of the radial change).** Write $Bf=-hf'$. The identity $\mathcal A_1 Bf=B\mathcal A_0 f$ for every smooth test supported within $0<r<\infty$ holds precisely when $h$ is constant and $\log\rho$ is affine in $r$. The same conclusion follows if two order-zero states with distinct positive responses have nonzero images under $B$ which realize their respective responses at order one.

**Proof.** Put $y=Bf$ and $Q=w'/w$. Then $\mathcal A_0 f=y'+Qy$. Differentiation gives

$$
\mathcal A_1 Bf-B\mathcal A_0 f
=-h'y'+2h(\log\rho)''y .
\qquad (237.31)
$$

The derivative of $2/r$ in $Q$ cancels the angular contribution. At any positive $r$ the first two derivatives of $f$ admit independent choices of $y,y'$. Both coefficients on the right must vanish. The converse follows by substitution.

For the two states, let $y_1,y_2$ be their respective first angular expressions. Equation (237.31) gives two homogeneous equations for $h'$ and $2h(\log\rho)''$. Their determinant is the Wronskian of $y_1,y_2$ up to sign. It cannot vanish on any open interval. Otherwise the solutions would be proportional on a subinterval where one is nonzero. Their distinct eigenvalues and uniqueness of solutions of the second-order equation exclude this. The two coefficients therefore vanish on a dense set and hence everywhere. $\square$

Normalizability forces $\rho=C e^{-r/a}$ for some $a>0$. With $R=\rho f$, (237.30) now gives

$$
\frac{\rho}{h}\mathcal A_\ell(R/\rho)=
-\frac1{r^2}\frac{d}{dr}\!\left(r^2\frac{dR}{dr}\right)
+\left[\frac{\ell(\ell+1)}{r^2}-\frac{2}{ar}+\frac1{a^2}\right]R .
\qquad (237.32)
$$

The inverse-radius coefficient has been recovered in a second way. For the regular bound solutions the correspondence (237.29) holds between $R_{n0}$ and $R_{n1}$ for every $n\geq2$. From (237.24), $R'_{n0}(0)=-R_{n0}(0)/a$. Thus the derivative of the ratio is $O(r)$ at the origin. It is not identically zero for $n\geq2$. Multiplication by $\rho$ restores exponential decay at infinity. It has the same response by (237.31). The regular order-one solution at that response is unique up to normalization.

## 237.12. Conclusion

The $2s$ and $2p$ expressions have different radial probabilities and the same reciprocal mean length. The count of available changes supplies the square $2j^2$ and the directional fraction $1/j$. Under the separate replacement and stationary comparison of §§237.2–4, the radial order is fixed by the admissible response and the common scale is recovered for every angular order.

Equation (237.29) states a more particular relationship than equality of the shell labels. The radial change relative to the ground expression, read along one direction, supplies another expression of that shell. Within the family (237.30), preservation of this change in two distinct shells fixes the exponential ground profile and the inverse-radius term. Merely assigning the same response to two states does not impose this relationship. The [supplement to this addendum](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/supplement-237-common-response-and-radial-node.md) constructs a change preserving both second-shell responses while displacing the radial node.

The enclosing One determines which changes may be counted together. Identification of the incidences, their common unit and the relationship retained when the angular reference changes are required for the physical application. The construction supplies a count representation of ideal hydrogenic form. Screening, relativistic corrections and the assignment of occupations in a many-electron atom require additional comparisons.

## References

[1] NIST Digital Library of Mathematical Functions, [§18.39(ii), hydrogenic radial functions, Eqs. 18.39.35–37](https://dlmf.nist.gov/18.39#E37).

[2] NIST Digital Library of Mathematical Functions, [§18.5, Rodrigues formulas and Laguerre expansion](https://dlmf.nist.gov/18.5#E12).

[3] NIST Digital Library of Mathematical Functions, [§18.21, Meixner to Laguerre limit](https://dlmf.nist.gov/18.21#E8).

[4] C. F. Dunkl, [A Laguerre Polynomial Orthogonality and the Hydrogen Atom](https://arxiv.org/abs/math-ph/0011021), §§2–3, for orthogonality at different dilations. For the conventional radial raising relation see M. Suzuki, [Hydrogen atom, radial wave function using ladder operators](https://bingweb.binghamton.edu/~suzuki/QuantumMechanicsII/4-2_Hydrogen_atom_operators.pdf).

## Formal verification

The five Lean 4.19.0 modules contain 70 named theorems. The discrete statements use whole counts or signed quantities after clearing denominators.

| Result | Lean modules |
|:---|:---|
| Common increments, two-mark test, incidence counts, edge balance and change of measure for square rates | Edits |
| Finite angular contrasts, preceding-level cancellation and separation of the radial comparison | Lifts |
| Binomial recursion, nonzero solution of every order in (237.18) and the coefficient rule for the continuous polynomial | Channels |
| Factorial moments after (237.26), the monic moment ratio and the cleared common length | Shell |
| Pointwise algebra in (237.31) and the two independent tests | Routes |

Summability, analyticity, the continuum limit, integration by parts and the differential equations as statements about functions are proved in the text. Lean verifies the finite identities used in those arguments. The choice of a physical comparison and its length calibration remain separate.
