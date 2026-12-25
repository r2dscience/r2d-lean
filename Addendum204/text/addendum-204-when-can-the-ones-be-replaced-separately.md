---
r2d_id: "addendum-204"
title: "R²D Addendum 204 — When Can the Ones Be Replaced Separately?"
subtitle: "Enclosing Compatibility, Independent Recombination, and the Origin of Hopf Topology"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 204
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-25"
promotion_basis: "explicit_author_authorization_2026-12-25"
date: "2026-12-24"
revision_date: "2026-12-25"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 24, 2026 · Revised December 25, 2026  
**Status:** Author-approved for canon publication

**I counted six. I separated the six into four and two. I covered the marks and retained both counts. Can I still tell whether the same six separate into five and one or one and five?**

## 204.1. What did I cover?

Let the marks be $a=(2,0)$ and $b=(1,1)$. For this example I count a planar mark by the sum of the squares of its two entries. The first comparison reads $\|a\|^2$ and $\|b\|^2$. The second reads

$$
\frac{\|a+b\|^2}{2},\qquad \frac{\|a-b\|^2}{2}.
\qquad (204.1)
$$

The sum mark is $(3,1)$. The difference mark is $(1,-1)$. I count ten halves and two halves. Now reverse the marks.

| Marks | First comparison | Second comparison |
|:---|---:|---:|
| $a,\ b$ | $4+2$ | $5+1$ |
| $-a,\ -b$ | $4+2$ | $5+1$ |
| $a,\ -b$ | $4+2$ | $1+5$ |
| $-a,\ b$ | $4+2$ | $1+5$ |

Suppose I may replace a pair and its common reversal with the same One. I write $[a,b]=[-a,-b]$. Separately I have $[a,0]=[-a,0]$ and $[0,b]=[0,-b]$. The two separate answers are identical in all four rows. The second comparison of the pair still distinguishes two answers.

I can recover the six. I can recover the four and the two. I can no longer tell whether their relative sign changed.

**If the ones can be replaced with the One, can I replace each of the ones separately and recover the same One?**

## 204.2. Does multiplication answer the question?

In [Part I, Appendix A.2](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html#a.2-axioms-of-boundary-indexed-recursive-counting), the enclosing boundary determines the compatible domain, the classification and the multiplicity of each class.

$$
\mathfrak M\subseteq\prod_i X_i,\qquad
\pi:\mathfrak M\longrightarrow I,\qquad W_j=|\pi^{-1}(j)|.
\qquad (204.2)
$$

[Addendum 172](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-172-what-does-multiplication-preserve.html) gives three beginnings and three endings. Three of the nine pairs complete a passage. The enclosure excludes the other six pairs. In §204.1 the difficulty is reversed. The same pair of separate answers belongs to two distinguishable complete answers.

Let $X$ be the set of complete answers distinguished by the permitted continuations. Let $A,B$ be the two sets of separate answers. Write $F:X\to A\times B$ for the joint report. For $s\in A\times B$, set $w_s=|F^{-1}(s)|$. Count each missing pair once and each complete answer beyond the first in an occupied pair once.

$$
D=\#\{s:w_s=0\},\qquad
E=\sum_s\max(w_s-1,0).
\qquad (204.3)
$$

**Theorem 204.1 (the two failures of recombination).** For finite answers,

$$
|X|+D=|A|\,|B|+E.
\qquad (204.4)
$$

Every pair determines exactly one complete answer if and only if $D=E=0$.

**Proof.** For each pair, $w_s+\mathbf 1_{\{w_s=0\}}=1+\max(w_s-1,0)$. Sum over the pairs. Vanishing $D$ means every pair occurs. Vanishing $E$ means that none occurs twice. $\square$

Take four complete answers. Report $(0,0)$ twice and $(1,1)$ twice. Each separate report has two possible values. Four equals two times two, yet $D=E=2$. The numerical product has concealed both failures in equal measure.

**What can I ask of each contribution separately that will settle both questions at once?**

## 204.3. What must a separate replacement preserve?

[Addendum 186](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html) asks which distinctions a permitted continuation can still read. Specify a comparison in which I can compose changes of reference, undo a change and recognize the unchanged reference $e$. Its marks form a group $G$. I have made no assumption about the order in which two marks compose. An inverse changes the reference. It says nothing about reversing a physical occurrence.

Let $m_+,m_-:G\to[0,\infty)$ be two counts. Require that both vanish together precisely at $e$. Define

$$
A=\{a:m_-(a)=0\},\qquad B=\{b:m_+(b)=0\}.
\qquad (204.5)
$$

Call a mark in $A$ pure for the plus comparison. A mark in $B$ is pure for the minus comparison. At this point I do not know whether two pure marks of the same kind compose to give another.

For each comparison retain the present count and the two lists of changes that would bring that count to zero.

$$
\mathcal R_\sigma(g)=
\big(m_\sigma(g),\ \{h:m_\sigma(gh)=0\},\ \{h:m_\sigma(hg)=0\}\big).
\qquad (204.6)
$$

For example, I ask whether appending $h$ would erase the plus count. If the answer is no, I need not say what the resulting count would be. I ask the same question with $h$ on the other side. The two lists coincide when the comparison commutes.

**Theorem 204.2 (separate replacement).** The following are equivalent.

1. For each $g$ there is an $a\in A$ with $\mathcal R_+(a)=\mathcal R_+(g)$ and a $b\in B$ with $\mathcal R_-(b)=\mathcal R_-(g)$.
2. The pure sets are subgroups, every $g$ has exactly one expression $g=ab$ with $a\in A,b\in B$, and every such pair satisfies

$$
ab=ba,\qquad m_+(ab)=m_+(a),\qquad m_-(ab)=m_-(b).
\qquad (204.7)
$$

The first statement asks two separate questions about $g$. Can the two answers be required to compose to give $g$ without assuming that they do?

## 204.4. Why do the two answers recover the whole?

**Proof of Theorem 204.2.** Let $b\in B$. Its plus count is zero. Any pure plus substitute for $b$ must therefore have both counts zero. It is $e$. The two lists in (204.6) give

$$
bh\in B\ \Longleftrightarrow\ h\in B,\qquad
hb\in B\ \Longleftrightarrow\ h\in B .
\qquad (204.8)
$$

The first equivalence gives closure under products. Taking $h=b^{-1}$ gives closure under inverses. Thus $B$ is a subgroup. Exchange the signs to obtain $A$. The common zero condition gives $A\cap B=\{e\}$.

Now take a pure plus substitute $a$ for $g$. Compare $g$ with the inverse of its substitute. Since either order cancels $a$, both orders must erase the plus count of $g$.

$$
ga^{-1}\in B,\qquad a^{-1}g\in B.
\qquad (204.9)
$$

The second inclusion writes $g=ab$ and the first writes $g=b'a$. If $ab=cd$ with $a,c\in A$ and $b,d\in B$, then $c^{-1}a=db^{-1}$ lies in both subgroups. Hence $a=c$ and $b=d$. The reversed factorization is unique by the same argument.

For any $g=ab$, uniqueness identifies $a$ as its pure plus substitute. Equation (204.9) now gives $aba^{-1}\in B$. Interchanging signs gives $bab^{-1}\in A$. Consequently $aba^{-1}b^{-1}$ lies in both subgroups and equals $e$. The factors commute. The two present counts in (204.6) give (204.7).

Conversely let (204.7) hold with the stated unique decomposition. Write any continuation $h=cd$. Then $gh=(ac)(bd)$ and $hg=(ca)(db)$. Their plus counts are precisely those of $ah$ and $ha$. Their minus counts are precisely those of $bh$ and $hb$. This proves the first statement. $\square$

**Corollary 204.2.1.** Once the two tests pass, the pure substitutes are unique. They preserve the entire respective count after every permitted left or right comparison.

I asked only which later counts were zero. I can now recover every later value. Even between two arbitrary marks $l,r$, the product rule gives $m_+(lgr)=m_+(lar)$ and $m_-(lgr)=m_-(lbr)$.

## 204.5. Can I test a rule already used to separate the parts?

Suppose two rules $E,F:G\to G$ return the retained marks. Repeating either rule leaves its answer unchanged. Applying the other rule to that answer gives the unchanged reference. Require the two answers to be $e$ together only at $e$.

$$
\begin{aligned}
E(Eg)&=Eg,& F(Fg)&=Fg,\\
F(Eg)&=e,& E(Fg)&=e,\\
Eg=Fg=e&\ \Longleftrightarrow\ g=e .
\end{aligned}
\qquad (204.10)
$$

**Theorem 204.3 (cancellation of equal answers).** Under (204.10), the rules are the two projections of an internal direct product if and only if each rule $H=E,F$ satisfies

$$
Hx=Hy\quad\Longrightarrow\quad
H(xy^{-1})=H(y^{-1}x)=e.
\qquad (204.11)
$$

**Proof.** Take two marks on which $H$ gives $e$. Applying (204.11) to them shows that the set of such marks is a subgroup. Now suppose $Hx=Hy$. Both $xy^{-1}$ and $y^{-1}x$ belong to that subgroup. Thus $xh$ belongs to it exactly when $yh$ does, since $(xh)(yh)^{-1}=xy^{-1}$. Likewise $hx$ belongs exactly when $hy$ does.

Put $y=Hx$. Repeatability gives $Hy=Hx$. The rule $H$ therefore returns a pure substitute with the same present answer and the same two lists of cancellations. The proof of Theorem 204.2 used only equality of the answers and a designated zero. Use the retained marks themselves as answers and $e$ as zero. The theorem supplies the product. Conversely a product projection preserves multiplication and inverses, which proves (204.11). $\square$

In particular I can take one part from $x$ and the other from $y$. I obtain

$$
(Eg)(Fg)=g,\qquad E\big((Ex)(Fy)\big)=Ex,\qquad F\big((Ex)(Fy)\big)=Fy .
\qquad (204.12)
$$

The test never asked me to try all mixed pairs. It asked what happens when I cancel two marks that had already given the same answer.

## 204.6. Does the shell itself require separate replacement?

In [Addendum 198](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html) the threshold counts are $C_2(s)=\pi s$ and $C_3(s)=4\pi s^{3/2}/3$. [Addendum 199](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html) specifies the retained comparison. Write $r=\sqrt{s}$. A section at height $z$ counts $\pi(r^2-z^2)$. Differentiate at fixed $z$ to obtain the strip measure $2\pi r\,dz$. The section vanishes at the endpoints. Integration over $[-r,r]$ gives $4\pi r^2$.

The fraction below height $r\,n\cdot u$ for unit readings $n,u$ is therefore $(1+n\cdot u)/2$. For a total $M$ the complementary counts are

$$
m_{u,\pm}=M\,\frac{1\pm n\cdot u}{2}.
\qquad (204.13)
$$

Distributing a fixed support $J$ uniformly over the calibrated shell gives $J/(4\pi r^2)$. This is where the inverse square enters. No common rotation of two marks was required.

**Counterexample.** Take ordinary addition on $\mathbb R^3$, $M(v)=\|v\|^2$ and $n(v)=v/\|v\|$ away from zero. Set both counts to zero at the origin. Every shell direction occurs. Every count has a pure representative. Indeed the repeatable rules

$$
E_+(v)=\sqrt{m_{u,+}(v)}\,u,\qquad
E_-(v)=-\sqrt{m_{u,-}(v)}\,u
\qquad (204.14)
$$

give the correct separate counts. Now begin at $-u$. Its plus count vanishes. Its only possible pure plus substitute is zero. Append $u$ to each.

| Starting mark | Plus count | After appending $u$ | New plus count |
|:---|---:|---:|---:|
| $-u$ | $0$ | $0$ | $0$ |
| $0$ | $0$ | $u$ | $1$ |

The same continuation distinguishes the two zeros. The whole shell, every present count and the ability to undo a comparison have survived. The proposed separate replacement has failed.

**Recursive replacement requires the distinctions specified by the enclosure to survive. Whether a pure part can carry those distinctions is a further question about that enclosure.**

## 204.7. What if both comparisons pass?

[Addendum 195](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html) asks what a common rotation of two planar marks leaves readable. Here I begin before the planes. I require the same complete mark to answer two different comparisons of the same shell.

Return to the six. In §204.1 I reversed $b$ and changed the second answer. Now I keep $a=(2,0)$ and reverse only the second entry of $b$. I ask both questions again. For a third comparison I give $b$ a negative quarter turn, taking $(x,y)$ to $(y,-x)$, and apply (204.1).

| $b$ | First comparison | Second comparison | Third comparison |
|:---|---:|---:|---:|
| $(1,1)$ | $4+2$ | $5+1$ | $5+1$ |
| $(1,-1)$ | $4+2$ | $5+1$ | $1+5$ |

I kept both answers. The third comparison still distinguishes the two ways of counting six.

**Must I assume that every direction on the sphere occurs? Or is one such distinction enough?**

For a unit reference $v$ write $Q_v(g)=(m_{v,+}(g),m_{v,-}(g))$ for the ordered pair of counts in (204.13). The complete shell reading of $g\ne e$ is $(M(g),n(g))$. Two different marks can give the same complete reading. What matters here is whether two different complete readings can give the same two reports.

**Theorem 204.4 (one distinction beyond two comparisons).** Let the reversible marks form a Hausdorff topological group $G$. The count $M:G\to[0,\infty)$ is continuous, vanishes precisely at $e$ and has compact sets $\{g:M(g)\le c\}$ for every $c$. Each $g\ne e$ has a single direction $n(g)\in S^2$ that varies continuously with $g$. At each of two unit references $u,w$ with $w\ne\pm u$, the counts (204.13), extended by zero at $e$, pass the separate replacement test of Theorem 204.2 on $G$.

Under these hypotheses the following are equivalent.

1. Two marks $g,h\ne e$ give $Q_u(g)=Q_u(h)$ and $Q_w(g)=Q_w(h)$, yet $n(g)\ne n(h)$.
2. At least one direction occurs on each side of the plane spanned by $u,w$.
3. The group $G$ is isomorphic as a topological group to $(\mathbb R^4,+)$ with $M$ the squared Euclidean length in these coordinates. On $M=1$ the reading $n$ is the Hopf projection $S^3\to S^2$ up to a choice of orientation.
4. Every direction on the sphere occurs.

In §204.2 I counted the complete answers above each joint report. Here statement 1 requires just one joint report with more than one complete answer. No sum over infinitely many reports is needed.

**Proof.** Choose coordinates on the sphere with $u=(0,0,1)$ and $w=(\sigma,0,\rho)$, where $\rho=u\cdot w$ and $\sigma=\sqrt{1-\rho^2}>0$. Write $(X,Y,Z)=M n$. Either report gives $M$ by addition. The two differences give $Z$ and $\sigma X+\rho Z$. The reports therefore fix $M,X,Z$ and hence $Y^2=M^2-X^2-Z^2$.

If two complete readings with those reports differ, their values of $Y$ must be nonzero and opposite. The comparison perpendicular to the plane distinguishes them. This proves that 1 implies 2.

Assume 2. I shall use the two signs of $Y$ in §204.12. First I ask what the two separate replacements alone require of the marks.

Call the two decompositions $AB$ and $CD$. A nonidentity mark in $A$ has reading $u$, since $n\cdot u=1$ forces $n=u$. The readings on $B,C,D$ are respectively $-u,w,-w$. Every factor of the first decomposition therefore intersects every factor of the second only at $e$.

All four factors are normal by Theorem 204.2. For $a\in A$ and $c\in C$, the commutator $aca^{-1}c^{-1}$ lies in $A\cap C$ and is $e$. The other three intersections give the same conclusion. Each factor of the first product commutes with both factors of the second. Thus all marks commute. Write addition henceforth.

The count of a part is bounded by $M$, so both counts are continuous even at zero. Their zero sets are closed. In either decomposition the pairs with sum of counts at most $c$ form a closed subset of the product of two compact sublevels. Addition maps this subset continuously and bijectively onto $M\le c$. Its inverse is continuous by compactness and the Hausdorff condition. Taking $c>M(g)$ gives continuity of the projections at $g$.

## 204.8. Can every part be read from the other comparison?

Write $P_A,P_B,P_C,P_D$ for the four projections. The first two sum to the identity, as do the last two. A mark pure at $u$ has a definite fraction of its count retained at $w$. A mark pure at $w$ gives the same fraction back at $u$.

$$
\lambda=\frac{1+u\cdot w}{2},\qquad 0<\lambda<1.
\qquad (204.15)
$$

Start with $a\in A$. Retain either part of the second comparison and return to the first. On $A$ put $T=P_A P_C$ and $R=P_A P_D$. Apply (204.13) at each retention.

$$
Ta+Ra=a,\qquad
M(Ta)=\lambda^2 M(a),\qquad
M(Ra)=(1-\lambda)^2 M(a).
\qquad (204.16)
$$

The map $P_A:C\to A$ is injective. A mark in its kernel lies in $C\cap B$. The count scales by $M(P_A c)=\lambda M(c)$ for $c\in C$. Its image $H=P_A(C)$ is closed. Indeed, within $M\le c$ in $A$ the image is exactly the continuous image of the compact sublevel $M\le c/\lambda$ in $C$. The same argument works for any closed subset of $C$.

To see that $H=A$, fix $a\in A$. Among all marks $x$ left over after subtracting an element of $H$ from $a$, take one of least count. Such a mark exists. The set

$$
\{x\in A: M(x)\le M(a),\ a-x\in H\}
\qquad (204.17)
$$

contains $a$ and is compact. If $x\ne0$, then $Rx=x-Tx$ is another remainder since $Tx\in H$. By (204.16) it has strictly smaller count. Hence $x=0$ and $a\in H$.

The projection is a continuous, closed bijection. Exchange the signs and the references to obtain all the other projections between the two decompositions. Each is an additive isomorphism with continuous inverse.

In $A\oplus B$ every mark in $C$ can therefore be written uniquely as $(p,Up)$, and every mark in $D$ as $(q,Vq)$. Both $U,V:A\to B$ are additive isomorphisms. We can now compare the two ways of counting the same sum.

## 204.9. What requires the count to be quadratic?

Set $f=M|_A$ and $g=M|_B$. The two decompositions count the same mark. Every $(a,b)\in A\oplus B$ occurs as $(p+q,Up+Vq)$. Thus

$$
f(p+q)+g(Up+Vq)=f(p)+g(Up)+f(q)+g(Vq).
\qquad (204.18)
$$

**Theorem 204.5 (quadratic count).** Let $A,B$ be abelian groups and $U,V:A\to B$ surjective additive maps. Suppose the joint map above is onto, (204.18) holds, and $f,g$ vanish at zero. If each count admits additive maps $T,R$ satisfying (204.16) for that count with a fraction strictly between zero and one, then each is the diagonal of a symmetric biadditive pairing.

**Proof.** Put $\Delta_h f(x)=f(x+h)-f(x)$. Change $p$ by $h$ and $q$ by $j$. Take the difference of the two differences in (204.18). Each term on the right depends on just one variable and disappears. For every $a,b$ we have

$$
\Delta_h\Delta_j f(a)+\Delta_{Uh}\Delta_{Vj}g(b)=0.
\qquad (204.19)
$$

Vary $a$ while holding $b$ fixed, then vary $b$ while holding $a$ fixed. Each second difference is independent of its starting mark. Surjectivity of $U$ and $V$ gives all increments on $B$.

Define $P(h,j)=\tfrac12(f(h+j)-f(h)-f(j))$. Twice $P$ is the second difference at zero. It is symmetric. Taking an increment in two successive steps gives additivity in that increment because the starting mark no longer matters. Hence $P$ is biadditive. The function $L(a)=f(a)-P(a,a)$ is additive by expansion. In particular $L(a)=(f(a)-f(-a))/2$.

Apply (204.16) to $a$ and $-a$. Then

$$
L(a)=L(Ta)+L(Ra)=\big(\lambda^2+(1-\lambda)^2\big)L(a).
\qquad (204.20)
$$

The coefficient is less than one. Thus $f(a)=P(a,a)$. The proof for $g$ is identical. $\square$

Both factors in Theorem 204.4 satisfy these conditions by §204.8. It remains to establish what kind of space these counts measure.

## 204.10. Where do the real multiples come from?

**Proof of Theorem 204.4, continued.** The pairing $P$ of Theorem 204.5 is continuous by its formula in terms of $f$. For any finite family $a_i\in A$ and integers $k_i$,

$$
\sum_{i,j} k_i k_j P(a_i,a_j)=f\Big(\sum_i k_i a_i\Big)\ge0 .
\qquad (204.21)
$$

Clear denominators for rational coefficients. Take limits in the coefficients to obtain a positive semidefinite matrix for all real coefficients. This argument has taken real multiples of numbers only.

Form the real span of symbols $[a]$ with pairing $\langle[a],[b]\rangle=P(a,b)$ and divide by the subspace of zero length. Biadditivity makes $[a+b]-[a]-[b]$ orthogonal to every symbol. It vanishes in the quotient. Further,

$$
\|[a]-[b]\|^2=f(a-b).
\qquad (204.22)
$$

Thus $a\mapsto[a]$ is additive, continuous and injective. On each compact count sublevel it is a homeomorphism onto its image. These images are precisely the intersections of the full image with centered closed balls. Hence the image is closed and its inverse is continuous locally at every point.

The two returns of (204.16) satisfy

$$
[a]=[Ta]+[Ra],\quad
\|[Ta]\|=\lambda\|[a]\|,\quad
\|[Ra]\|=(1-\lambda)\|[a]\|.
\qquad (204.23)
$$

The two lengths add to the length of their sum. Equality in the triangle inequality gives $[Ta]=\lambda[a]$. Repeat the return $j$ times. Every integer multiple of $\lambda^j[a]$ belongs to the image. For any real $t$ choose $k_j$ nearest to $t/\lambda^j$. Then $k_j\lambda^j[a]\to t[a]$. Closedness gives the entire line.

The image is now a real inner product space with compact unit ball. In infinite dimension one could successively choose orthogonal unit vectors at mutual distance $\sqrt2$, contradicting compactness. The same argument applies to $B$. Since the factors are isomorphic, they have equal finite dimension. Indeed every continuous additive map between the spaces so obtained is real linear, first on rational multiples and then by continuity.

The sum of the component counts equals $M$ in both decompositions. With the inner product just derived on $A\oplus B$, this makes $C$ and $D$ orthogonal as well.

## 204.11. Which part of the shell is still undetermined?

Keep the coordinates of §204.7. For a complete mark $(a,b)$, I can now express the total $M$ and the three differences as

$$
N=\|a\|^2+\|b\|^2,\qquad (X,Y,Z)=N n(a,b).
\qquad (204.24)
$$

Set all three differences to zero at the origin. They are continuous there since each is bounded in magnitude by $N$.

Every nonzero mark $(p,Up)\in C$ lies at $w$. Its two counts at $u$ are in the proportions $1+\rho$ and $1-\rho$. Hence

$$
\|Up\|^2=\tau^2\|p\|^2,\qquad
\tau=\sqrt{\frac{1-\rho}{1+\rho}},\qquad
(\sigma,\rho)=\frac{(2\tau,1-\tau^2)}{1+\tau^2}.
\qquad (204.25)
$$

Use the isometry $U/\tau$ to identify $B$ with $A$. The second decomposition consists of $(p,\tau p)$ and $(-\tau q,q)$. Solving for $p,q$ gives $p=(a+\tau b)/(1+\tau^2)$ and $q=(b-\tau a)/(1+\tau^2)$. The differences in the two comparisons are therefore

$$
\begin{aligned}
Z&=\|a\|^2-\|b\|^2,\\
\sigma X+\rho Z
&=\frac{\|a+\tau b\|^2-\|b-\tau a\|^2}{1+\tau^2}\\
&=\rho Z+2\sigma\langle a,b\rangle .
\end{aligned}
\qquad (204.26)
$$

Because $\sigma>0$, the second comparison fixes $X=2\langle a,b\rangle$ at every permitted angle. The same shell requires $X^2+Y^2+Z^2=N^2$. Substitute the two known differences.

$$
Y^2=4\big(\|a\|^2\|b\|^2-\langle a,b\rangle^2\big).
\qquad (204.27)
$$

The right side is four times the squared area of the parallelogram spanned by $a,b$. The two comparisons have determined its magnitude. What does it take to read both signs continuously?

## 204.12. Why must each contribution have two coordinates?

Let $d$ be the common dimension of $A,B$. By statement 2 the reading $Y$ takes both signs. Even one nonzero value in (204.27) requires two independent vectors. Thus $d\ge2$.

Suppose $d\ge3$. At every ordered independent pair $(a,b)$, equation (204.27) requires $Y\ne0$. Take two such pairs $(a,b)$ and $(c,d')$. Choose $t$ outside both lines spanned by $a$ and $c$. Connect the pairs in three steps.

$$
(a,b)\ \longrightarrow\ (a,t)\ \longrightarrow\ (c,t)\
\longrightarrow\ (c,d').
\qquad (204.28)
$$

In each step one vector is held fixed. The other can move along a continuous path avoiding the line of the fixed vector. To see this, resolve the moving vector along that line and perpendicular to it. Interpolate the parallel component. The perpendicular space has dimension at least two, so its nonzero vectors can be joined without meeting zero.

Every pair along this path remains independent. Thus $Y$ must have the same sign on all independent pairs. The dependent pairs give zero. This contradicts the two signs required by statement 2.

We are left with $d=2$. Choose an orientation in the common plane. Equation (204.27) gives $Y^2=4\det(a,b)^2$. Ordered pairs of positive determinant form one connected set. Write $b=s a+t Ja$, where $J$ is a positive quarter turn. Vary $s$ to zero and $t>0$ to one. Then move $a$ continuously to a fixed unit vector while keeping it nonzero. For negative determinant use $t<0$ and end at minus one.

On each of these two sets $Y$ has constant sign. Both signs must occur. Reversing the choice of orientation if necessary yields

$$
(X,Y,Z)=
\big(2a\cdot b,\ 2\det(a,b),\ \|a\|^2-\|b\|^2\big).
\qquad (204.29)
$$

Dependent pairs satisfy the same formula by (204.27). The two planar marks now have four real coordinates. In §204.1 I supplied the planes to make the question visible. Here one distinction left readable after both comparisons has required them.

## 204.13. Why does the reference turn once?

Identify each plane with $\mathbb C$. On $N=1$ put $\zeta=X+iY$ and $z=Z$. Equation (204.29) becomes

$$
(a,b)\longmapsto(\zeta,z)=
\big(2\overline a b,\ |a|^2-|b|^2\big),\qquad |a|^2+|b|^2=1.
\qquad (204.30)
$$

This proves that 2 implies 3. A common rotation $(a,b)\mapsto(\eta a,\eta b)$ with $|\eta|=1$ preserves the reading. Conversely the reading fixes both lengths. If $a\ne0$, rotate the first mark into agreement with the first mark of any other pair giving the same reading. Equality of $\overline a b$ now forces the second mark into agreement. If $a=0$, the second mark alone fixes the rotation. This includes both poles.

There are two ways of choosing a local reference. Make the first nonzero mark positive real or make the second nonzero mark positive real. With $\alpha=\sqrt{(1+z)/2}$ and $\beta=\sqrt{(1-z)/2}$ the choices are

$$
s_A=\left(\alpha,\frac{\zeta}{2\alpha}\right)\quad(z\ne-1),
\qquad
s_B=\left(\frac{\overline\zeta}{2\beta},\beta\right)\quad(z\ne1).
\qquad (204.31)
$$

Take any $(\zeta,z)$ with $|\zeta|^2+z^2=1$. For $z\ne-1$ the second entry of $s_A$ has squared length $|\zeta|^2/(4\alpha^2)=(1-z)/2$. Thus $s_A$ has unit count and (204.30) gives $(\zeta,z)$. At $z=-1$ the pair $(0,1)$ supplies the remaining pole. This proves that 3 implies 4.

If every direction occurs, both sides of the plane are represented. Thus 4 implies 2. The two directions might have been supplied at different totals. To recover 1 I need them at the same total. We have proved that 2 gives the representation in 3. In those coordinates take the unit pairs $(1,i)/\sqrt2$ and $(1,-i)/\sqrt2$. Their readings are $(0,1,0)$ and $(0,-1,0)$. Both give $(1/2,1/2)$ at each of $u,w$, since both directions are perpendicular to the plane of the references. This proves 1 and completes the equivalence.

On the equator put $\zeta=e^{i\theta}$. The same reading is represented by

$$
s_A=\frac{(1,e^{i\theta})}{\sqrt2},\qquad
s_B=\frac{(e^{-i\theta},1)}{\sqrt2},\qquad
s_A=e^{i\theta}s_B .
\qquad (204.32)
$$

One circuit changes the reference by one turn. Reversing orientation reverses its sign. This is the Hopf fibration $S^1\to S^3\to S^2$ of Addendum 195. $\square$

**Existence.** Take the additive group of two planar marks with (204.29) divided by $N$ away from zero. For $u$ retain $(a,0)$ and $(0,b)$. For a perpendicular $w$ retain $(p,p)$ and $(q,-q)$, with $p=(a+b)/2$ and $q=(a-b)/2$. These rules satisfy (204.10) and (204.11). Their counts are those of §204.1. The representatives in (204.31) cover the sphere. Thus the hypotheses have a common realization.

The common rotation in (204.30) identifies complete marks for the shell reading. The replacements in Theorem 204.2 act on the marks before that identification. Section 204.1 showed what happens if I identify the parts independently.

**Can both replacements pass without the extra distinction?** Take ordinary addition on $\mathbb R^d\oplus\mathbb R^d$ for any $d\ge3$. Keep $N,X,Z$ from (204.24) and (204.26), but always take the nonnegative square root for $Y$ in (204.27). The resulting $n=(X,Y,Z)/N$ is a continuous unit reading away from zero.

At the $Z$ reference the pure parts are $(a,0)$ and $(0,b)$. At the $X$ reference they are $(p,p)$ and $(q,-q)$ as above. In both cases these orthogonal parts add to the original mark and their squared lengths give the two counts. Both comparisons pass Theorem 204.2. Yet the reports now determine $Y$ as well. The entire lower half with $Y<0$ has been folded onto the upper half. No third shell comparison can distinguish two readings with the same two reports.

## 204.14. How often can I repeat an exact comparison?

The marks add in either order. Does it follow that I can retain the two contributions in either order?

Start at a nonzero $a$ pure for $A$. Retain $A$ and then $C$. Reverse the order and compare the counts.

$$
M(P_C P_A a)=\lambda M(a),\qquad
M(P_A P_C a)=\lambda^2 M(a).
\qquad (204.33)
$$

Both are positive. The second is strictly smaller. Intersecting a fixed list with two fixed subsets would give the same answer in either order. The two retentions cannot both act that way. The first retention has changed the mark available to the second comparison.

Alternate positive retentions at $w$ and $u$. The successive counts are $M,\lambda M,\lambda^2 M,\ldots$. They decrease strictly and remain positive. Unlimited exact repetition would therefore require infinitely many distinguishable marks.

**Theorem 204.6 (exact repetition in a fixed unit).** Write $\lambda=p/q$ in lowest terms with $0<p<q$. Starting at a positive integer count $m$, an integer record of $h$ exact retentions in the same unit exists if and only if

$$
q^h\mid m.
\qquad (204.34)
$$

**Proof.** Write $m_0=m$ and $q m_{i+1}=p m_i$. Iteration gives $q^h m_h=p^h m$. Coprimality gives the required divisibility. Conversely, if $m=q^h k$, put $m_i=p^i q^{h-i}k$ for $0\le i\le h$. Each count is integral and every step has the specified ratio. $\square$

For two perpendicular references I must divide by two each time. Six allows the first retention of three. A second would require three halves. Eight allows three exact retentions, giving four, two and one. The arithmetic specifies which numerical records are possible. The enclosure must still permit the corresponding changes.

The six in §204.1 was divided in two comparisons of the original pair. Here I used the output of one comparison as the input to the next. That difference determines whether the unit survives.

## 204.15. What did the enclosing One preserve?

Return to the two marks $a=(2,0)$ and $b=(1,1)$. We can now give the complete answer to the opening question. Equation (204.29) gives

$$
\begin{aligned}
(a,b)&:\quad (X,Y,Z)=(4,4,2),\\
(a,-b)&:\quad (X,Y,Z)=(-4,-4,2),\\
(a,(1,-1))&:\quad (X,Y,Z)=(4,-4,2).
\end{aligned}
\qquad (204.35)
$$

The first split retains $N=6$ and $Z=2$. The second split reads $(N+X)/2$ and $(N-X)/2$. All three readings give the same four and two. The first row gives five and one. The second gives one and five. Reversing both marks together changes none of the three differences.

Now compare the first and third rows. Both retain four and two. Both retain five and one. The negative quarter turn of §204.7 reads $(N+Y)/2$ and $(N-Y)/2$. Only here do the two answers exchange places.

What disappeared when I kept just the four and the two? I lost the relative sign that the second comparison could read. What was still missing when I also kept the five and the one? The orientation of the pair. The third comparison could read it. A common reversal preserves both relationships.

Theorem 204.2 locates the permission required for independent replacement. At each comparison a pure part must be able to answer for its count and for every way that count can vanish. Theorem 204.4 applies this requirement twice to the same continuous shell. I need only one instance in which a third comparison still distinguishes the two complete readings. Under the stated conditions the two planes, the common rotation, its single turn and every direction on the sphere follow.

The example of §204.6 satisfies the shell count and fails the replacement test. The inverse square and the Hopf projection therefore answer different questions. In the terminology of [Part IV, §4.37](https://r2dscience.github.io/r2d-canon-publication/canon/part-iv.html#fields-are-horizontal-reads-of-enclosing-organization), a field describes how the enclosing relationship is read across references. The enclosing relationship specifies what can count as one in each comparison.

**The One can preserve a relationship that neither of the ones can carry separately.**

### Formal verification

The accompanying Lean development proves Theorems 204.1–204.3, 204.5 and 204.6, Corollary 204.2.1 and the counterexample of §204.6.

For Theorem 204.4, Lean proves that a single joint report with two distinct complete readings forces opposite signs. Starting with the real comparison space and the two differences of (204.26), it proves all four conditions equivalent. The proof derives dimension two for each contribution, establishes the connectedness arguments in §204.12, fixes the orientation up to a common choice, and recovers every direction at unit total. It also checks the three comparisons of six and a folded example in which both replacement tests pass without the extra distinction.

The construction of the comparison space from the original group hypotheses in §§204.7–204.11 uses separately verified results joined by the written argument. Lean verifies the unique transition on the equator. The construction of the local sections as a bundle and the interpretation of that transition as winding once remain in the text.
