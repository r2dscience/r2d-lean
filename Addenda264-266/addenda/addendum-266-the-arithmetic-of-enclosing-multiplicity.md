---
r2d_id: "addendum-266"
title: "R²D Addendum 266 — The Arithmetic of Enclosing Multiplicity"
subtitle: "Seven phases, integer polynomials and the pressure of the cubic Ising model"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 266
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2027-01-01"
promotion_basis: "explicit_author_authorization_2027-01-01"
date: "2027-01-01"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · January 1, 2027

**Status** Research addendum · Author-approved for canon publication

## Abstract

A single Ising site belongs to six bonds. Each bond can be read separately. All six readings must agree about the state of the site. This elementary requirement of enclosing compatibility has an arithmetic expression involving seven roots of unity.

In [their arithmetic construction of the three-dimensional Ising pressure](https://arxiv.org/abs/2612.31314v1), Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun derive a sequence of integer polynomials. I start from the compatible counts of Addenda 264 and 265, recover their normalization and give a counting derivation of the integrality and finite reach of each coefficient. I then follow their moment argument to the pressure and its truncation bound.

The accompanying computation reproduces all 168 coefficients through order twelve. The Ising geometry and its uniform pair law are specified throughout.

## 266.1 What is being added?

Let $V=L^3$ denote the number of sites in a periodic simple cubic lattice of side $L\ge4$. Let $S$ be the set of marked sites, $m=|S|$, $e(S)$ the number of internal marked edges and $p(S)=3m-e(S)$ half the number of crossing bonds. Let $a$ and $b$ be the site and pair ratios of Addendum 265. Divide each count by the all-unmarked count and sum over the readings. This gives

$$
Q_V(t,y)=\sum_{S}t^{|S|}y^{p(S)},\qquad
t=ab^3,\quad y=b^{-1}.
\tag{266.1}
$$

For fixed $m,p$, the coefficient of $t^m y^p$ counts the subsets having those two readings. For example, the lattice of side four has $64$ sites and $192$ bonds. Among its $\binom{64}{2}=2016$ pairs, exactly $192$ share a bond.

| Marked set | $m$ | $e$ | $p$ | Contribution to $Q_V$ |
|:---|---:|---:|---:|---:|
| Empty | 0 | 0 | 0 | $1$ |
| Single site | 1 | 0 | 3 | $64ty^3$ |
| Two adjacent sites | 2 | 1 | 5 | $192t^2 y^5$ |
| Two nonadjacent sites | 2 | 0 | 6 | $1824t^2 y^6$ |

The integrality of the pressure coefficients requires an explanation. The pressure takes a logarithm and divides by the volume. A change of variable then removes a power of $1-y$ at every order. Why should integer polynomials survive all three operations?

## 266.2 Why seven phases?

Give every end of a bond its own temporary binary reading. At site $v$ let $k_v$ count the marked ends and let $s_v$ denote the intended site bit. The difference

$$
r_v=k_v-6s_v,\qquad -6\le r_v\le6
\tag{266.2}
$$

vanishes exactly when every end agrees with the site. If $s_v=0$ every end must read zero. If $s_v=1$ every end must read one. The extremes make the total decisive.

**Proposition 266.1.** At degree $d$, the least positive modulus that tests this agreement for every assignment by a single congruence is $d+1$.

**Proof.** Every mismatch has magnitude at most $d$. Any larger modulus leaves only zero. For $1\le q\le d$, mark exactly $q$ ends at a site whose bit is zero. The mismatch passes modulo $q$ and the ends disagree with the site. $\square$

For a primitive seventh root $\zeta$, geometric summation therefore gives

$$
\frac1{7}\sum_{j=0}^{6}\zeta^{jr_v}
=\mathbf{1}_{r_v=0}.
\tag{266.3}
$$

If $\zeta^{r_v}=1$, all seven summands equal one. Otherwise multiplication of the sum by $1-\zeta^{r_v}$ leaves $1-\zeta^{7r_v}=0$.

For example, a site reading one with five marked ends gives $r_v=-1$. Its seven phase contributions cancel. If all six ends are marked, every phase contributes one. A modulus of six would also admit a site reading zero with all six ends marked.

There is also an integer test. On a term of exponent $r$, the operator $\delta=z\,\partial_z$ has eigenvalue $r$. The product below kills every possible nonzero mismatch. At zero it acts by the stated integer.

$$
\prod_{j=1}^{6}(j^2-\delta^2)
\quad\longrightarrow\quad
(6!)^2\,\mathbf{1}_{r=0}.
\tag{266.4}
$$

The seven phases have a precise job. They enforce one answer across six comparisons. There are still only two readings of the site. The minimum seven concerns this uniform cyclic test. Direct equality testing and the integer operator encode the same permission differently.

## 266.3 The trace counts compatible assignments

Write $a=ty^3$, $b=1/y$ and introduce a separate formal variable $z_v$ at each vertex. Encode the site reading and the two independent bond ends by the Laurent polynomial

$$
\Phi=\prod_v(1+a z_v^{-6})
\prod_{\langle v,w\rangle}(1+z_v+z_w+b z_vz_w).
\tag{266.5}
$$

The four terms of a bond represent its four possible pairs of end readings. Only the doubly marked pair receives $b$. Expanding these factors before collecting like terms assigns exponent $r_v$ to $z_v$.

**Theorem 266.2.** Average $\Phi$ over all independent substitutions $z_v\mapsto\zeta^{j_v}z_v$ with $0\le j_v<7$. The result equals $Q_V(t,y)$.

**Proof.** The average of each monomial is a product of the local agreement tests (266.3). For a fixed set of marked sites there is exactly one surviving assignment of bond ends. Each end takes its site's reading. The surviving monomial has no auxiliary variable and weight $a^m b^{e(S)}=t^m y^{p(S)}$. Summing gives (266.1). $\square$

### A check on two adjacent marks

The two site choices give $a^2$. Their shared bond gives $b$ and the ten crossing bonds have just one marked end apiece. The surviving monomial weighs $a^2b=t^2y^5$. If we separate the marks we lose the factor $b$ and recover $t^2y^6$. The two coefficients counted directly in §266.1 therefore represent the same comparison as the square in Addendum 265.

### The arithmetic representation

Let $k=\mathbb Q(\zeta,t,y)$, with algebraically independent $z_v$, and put $F=k(z_v^7:v)$, $E=k(z_v:v)$. The extension has degree at most $7^V$ by adjoining one root at a time. Independent rotations give $7^V$ distinct automorphisms fixing $F$. Equality follows, and the rotations exhaust the group. In characteristic zero the field trace sums these conjugates. Thus

$$
Q_V(t,y)=7^{-V}\operatorname{Tr}_{E/F}\Phi .
\tag{266.6}
$$

Each rotation commutes with the Euler derivatives $z_v\partial_{z_v}$. This is the agreement content of the trace in [Li et al., §3.1](https://arxiv.org/html/2612.31314v1#S3.SS1). The R²D connection to [Addendum 182](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-182-counting-before-the-shared-index.md#L114-L160) is direct. Several tests refer to one occurrence and its common answer contributes once.

## 266.4 Why the logarithmic coefficients are integers

Put $u=t/(1+t)$, $z=u(1-u)$, $\xi=(1-y)z$ and $R=Q_V/(1+t)^V$. From here on $z$ is a scalar series coordinate. The vertex variables have been removed. With $y$ formal, define $P_{V,n}$ by

$$
-\frac1V\ln R=\sum_{n\ge1}\frac{P_{V,n}(y)}{n}\xi^n.
\tag{266.7}
$$

**Theorem 266.3.** Each $P_{V,n}$ is an integer polynomial in $y$ of degree at most $2n$.

**Proof, first remove the orientation.** The complement of $S$ has the same crossing count. Thus $R=\sum_S u^{|S|}(1-u)^{V-|S|}y^{p(S)}$ is invariant under $u\mapsto1-u$. Its leading degree in $u$ is even. Subtract the signed leading coefficient times the matching power of $u(1-u)$ and repeat. This gives $R=1+\sum_{j\ge1}f_j(y)z^j$ over the integers. The coefficient of $u^j$ involves at most $j$ marks, so its degree in $y$ is at most $3j$. Triangular substitution preserves this bound for $f_j$.

**Next extract the power of $1-y$.** Regard the sum as the formal average of $y^p$ over independent bits with parameter $u$. This is a polynomial identity. The coefficient of $(y-1)^k$ averages $\binom{p}{k}$. Since $p=3\sum_i x_i-\sum_{\langle i,j\rangle}x_ix_j$, reducing $x_i^r=x_i$ for $r\ge1$ gives degree at most $2k$ in the bits. Averaging gives degree at most $2k$ in $u$, hence at most $k$ in $z$. Thus $(1-y)^j$ divides $f_j$. The logarithm preserves this order of vanishing coefficient by coefficient.

**Finally remove the volume.** Let $D$ be the fraction of weight with a specified site marked. Translation invariance gives $D=tQ'_V/(VQ_V)$. The numerator for that site is integral and $Q_V(0,y)=1$. Logarithmic differentiation yields

$$
-\frac zV\frac{d}{dz}\ln R=\frac{1+t}{1-t}(u-D).
\tag{266.8}
$$

The right side is integral in $t,y$ as a series in $t$. The inverse series $t=z(1+t)^2$ is integral by recursion. The coefficient of $z^n$ has degree at most $3n$ and is divisible over the rationals by $(1-y)^n$. Its leading divisor coefficient is a unit, so division is exact over the integers and leaves degree at most $2n$. $\square$

For the first order, one mark contributes $Vy^3t$ to $Q_V$. Dividing by $(1+t)^V$ changes that first coefficient to $V(y^3-1)$. The negative logarithm per site gives $1-y^3$. Removing $1-y$ leaves $1+y+y^2$. This example displays the two cancellations used at every order.

## 266.5 One finite calculation at each order

Give each site a separate marking variable in $Q_V$. In $\ln Q_V$ a monomial with disconnected support has zero coefficient. To see this, set all variables outside the support to zero. The remaining partition sum factors over the disconnected components. Its logarithm adds their separate contributions.

Differentiating with respect to the variable at the chosen site keeps only terms involving that site. A connected support at total degree $n$ contains at most $n$ sites. Each lies within $n-1$ edges of the chosen site. For $L>2n$ the needed neighborhood agrees with that of the infinite cubic lattice. All lower orders agree as well. Write $P_n$ for the stabilized polynomial and $D_m(y)$ for the stabilized coefficient of $t^m$ in $D$.

This also explains why the calculation can start at a single site. A connected set can be translated through the lattice. Differentiating at the chosen site counts its placements relative to that site. Their number at a given order stops changing once the periodic boundary is beyond their reach.

### From the marked fraction to the pressure

Extract the coefficient of $z^n$ in (266.8). In the formal residue, $dz/z=(1-t)dt/[t(1+t)]$ cancels the prefactor. Substitute $z^{-n}=(1+t)^{2n}t^{-n}$. This gives the moment transform of [Li et al., Theorem 4.3](https://arxiv.org/html/2612.31314v1#S4.SS2), with their $G_m=-D_m$.

$$
(1-y)^n P_n(y)=
\binom{2n-1}{n-1}-\sum_{m=1}^{n}\binom{2n}{n-m}D_m(y).
\tag{266.9}
$$

For example $D_1=y^3$ and $D_2=6y^5-7y^6$. One marked neighbor gives the correction $6y^6(y^{-1}-1)$ and normalization subtracts $y^6$. Equations (266.8)–(266.9) give

$$
P_1=1+y+y^2,\quad
P_2=3+6y+9y^2+8y^3+7y^4.
\tag{266.10}
$$

### How the program obtains the inputs

At root $v$ delete the root and compare its two possible readings. Marking it multiplies the activity at each remaining neighbor by $b$. Apply the changes one neighbor at a time. Each multiplies the current partition sum by $1+(b-1)D_w$, using the marked fraction after the preceding changes. Multiply these factors by the current activity of $v$ to obtain its odds $O_v$. Then $D_v=O_v/(1+O_v)$. Each descent introduces a factor of $t$, so truncating the recursion at depth $n$ suffices through order $n$.

## 266.6 From the roots to a uniform bound

Take $0<y\le1$. With $\kappa=\sqrt y$, give each end of a bond its own variable. Its polynomial is $1+\kappa(z+w)+zw$. For $|z|<1$,

$$
|1+\kappa z|^2-|\kappa+z|^2=(1-\kappa^2)(1-|z|^2)\ge0 .
\tag{266.11}
$$

Hence no zero has both variables in the open unit disk. Multiply over the bonds and impose equality of the end readings at each site by repeated contraction $A+Bz+Cw+Dzw\mapsto A+Du$. For fixed remaining variables inside their disks, the diagonal polynomial $A+(B+C)z+Dz^2$ has no zero inside. The product of its roots gives $|D|\le|A|$ when $D\ne0$. Also $A\ne0$. Each contraction therefore preserves nonvanishing inside the disk.

After all contractions, set each site variable equal to $t$. Each crossing supplies $\kappa$ and each marked site supplies $t$, yielding $Q_V$. Complement symmetry excludes zeros outside the disk. Thus all its roots have the form $e^{i\theta_j}$.

### A moment for every order

Put $\lambda_j=\cos^2(\theta_j/2)$, $s=4t/(1+t)^2$ and $M_n=V^{-1}\sum_j\lambda_j^n$. A conjugate pair gives the normalized factor

$$
\frac{1-2t\cos\theta_j+t^2}{(1+t)^2}
=1-\frac{4t}{(1+t)^2}\cos^2(\theta_j/2)=1-s\lambda_j .
\tag{266.11a}
$$

The two roots have the same $\lambda_j$, which accounts for the factor $1/2$ in the sum over all roots. A root at $-1$ contributes $\lambda_j=0$. Expanding for $0\le s<1$ gives

$$
-\frac1V\ln R=\sum_{n\ge1}\frac{M_n}{2n}s^n,\qquad
\frac{M_n}{2}=\left(\frac{1-y}{4}\right)^n P_{V,n}(y).
\tag{266.12}
$$

For $0<t<1$, differentiating the first identity and using (266.8) gives

$$
\frac1V\sum_j\frac1{1-s\lambda_j}
=\frac{1-2D}{\sqrt{1-s}}\le\frac1{\sqrt{1-s}}.
\tag{266.13}
$$

Choose $s=n/(n+1)$. On $[0,1]$, the function $\lambda^n(1-s\lambda)$ increases to $1/(n+1)$, as its derivative is $n\lambda^{n-1}(1-\lambda)$. Divide by $1-s\lambda$ and average. This proves $0\le M_n\le1/\sqrt{n+1}$ uniformly in the volume, following Li et al., Lemma 5.2.

## 266.7 The pressure and its remainder

For $n\ge2$, rationalizing the difference of inverse square roots gives

$$
\frac1{2n\sqrt{n+1}}\le
\frac1{\sqrt{n-1}}-\frac1{\sqrt n}.
\tag{266.14}
$$

Consequently the tail of (266.12) after $N\ge1$ terms is bounded by $s^{N+1}/\sqrt N$ for $0\le s\le1$. The bound first holds for every finite tail by telescoping. It gives convergence at $s=1$ by comparison. Continuity identifies the value there with the finite-volume logarithm. Complement symmetry handles $t>1$ by replacing $t$ with $1/t$.

Use the conventional energy reference $Z_V=\exp[V(3K+h)]Q_V$, $t=\exp(-2h)$ and $y=\exp(-4K)$. Thus $s=1/\cosh^2 h$. Each polynomial through order $N$ stabilizes for $L>2N$. Write $p_N$ for the stabilized pressure truncation, $f_L$ for the pressure per site in a box of side $L$ and $E_N=s^{N+1}/\sqrt N$. Then $f_L\le p_N\le f_L+E_N$ for these boxes.

Take one box large enough for orders $M,N$. This gives $p_N-E_N\le p_M$ for every $M$. Hence $x=\inf_M p_M$ exists and $x\le p_N\le x+E_N$. It follows that $x-E_N\le f_L\le x+E_N$ in all sufficiently large boxes. As $E_N$ tends to zero, both sequences converge to $x$.

**Theorem 266.4 (Li et al., Theorem 6.1, in the counting coordinates).** For $0<y\le1$ and real $h$, the dimensionless pressure is

$$
\psi=\lim_{L\to\infty}\frac{\ln Z_V}{V}
=\ln(2\cosh h)+3K
-\sum_{n\ge1}\frac{P_n(y)}{n}
\left(\frac{1-y}{4\cosh^2 h}\right)^n .
\tag{266.15}
$$

With $\psi^{[N]}$ the truncation after order $N$,

$$
0\le\psi^{[N]}-\psi\le\frac{s^{N+1}}{\sqrt N}.
\tag{266.16}
$$

This is the pressure and error estimate of [Li et al., §6.1](https://arxiv.org/html/2612.31314v1#S6.SS1). The estimate includes zero field. For example, at $h=0$ it gives a worst-case error of $1/\sqrt{12}$ after twelve rows. Matching the integer coefficients exactly and approximating the pressure to high precision are separate tests. The bound controls pressure. Derivatives at a critical point require separate estimates.

### What the arithmetic preserves

A bond endpoint can be represented by its own variable while we calculate. For the enclosure to count a complete realization, all those variables must return one answer at their common site. The arithmetic projection enforces that condition exactly. The log count selects connected contributions. The expansion at a chosen site explains why the division by the number of sites is exact. Each step identifies a specific distinction the calculation must preserve.

## 266.8 Evidence and proof scope

The comparison was made against the [coefficient table at revision 3c6e929](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/data/b_nk_n1_to_34.csv). The calculation starts with the six neighbors of a site in the simple cubic lattice. The program evaluates the rooted recursion, applies (266.9) and divides by $(1-y)^n$ by repeated cumulative sums, requiring a zero terminal remainder each time. It opens the comparison table only after calculating the rows.

| Test | Result |
|:---|---:|
| Pressure polynomials computed | 12 |
| Coefficients compared | 168 |
| Disagreements | 0 |
| Coefficients in the twelfth row | 25 |

The accompanying Lean project verifies the coefficient identities again by multiplying the output rows by $(1-y)^n$. The check is an equality of entire lists of signed integers on both sides of (266.9). The inputs $D_m$ come from the finite computation. No division by a numerically small quantity enters the check.

### What Lean establishes

- **R2D.Filter** proves the least modulus, the finite agreement projection, the integer Euler test and the weighted partition identity. The phase sum uses explicit primitive-root laws.
- **R2D.Division** proves the integer division step for every order, given the degree bound and vanishing coefficients at $y=1$.
- **R2D.Arithmetic and R2D.Rows** prove the evaluation identities for the coefficient transform and check orders one through twelve from the supplied density rows.
- **R2D.Moment and R2D.Tail** establish the integer moment inequality, its finite rational average under the resolvent estimate, and the finite telescoping bound under the stated scalar laws.
- **R2D.Limit** proves convergence of the boxes and truncations to the same value, given the stable bounds, error decay and order completeness.

The field trace, all-orders vanishing, stabilization, complex nonvanishing and the resolvent identity have written proofs. The real-number estimates supply the hypotheses of the Lean limit theorem. The project does not verify the Python recursion in Lean or audit [the authors’ Lean project](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/tree/3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4/3d-ising-lean/Ising/PaperII).

### Source and relation to the canon

Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun, [*An exact solution to the three-dimensional Ising model: the arithmetic construction*](https://arxiv.org/abs/2612.31314v1), version 1, December 18, 2026, §§2–6. Here $P_n$ denotes their $\mathrm{Pal}_n$. [Addendum 259](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-259-from-boltzmann-to-the-absolute-shtuka.md) describes the wider relationship between counting and arithmetic. The present correspondence concerns the specified Ising model.

[Lean companion](https://github.com/r2dscience/r2d-lean/tree/main/Addenda264-266) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/THEOREMS.md) · [Axiom audit](https://github.com/r2dscience/r2d-lean/blob/main/Addenda264-266/verification/axioms.log)
