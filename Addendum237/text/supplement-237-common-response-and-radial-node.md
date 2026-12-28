---
title: "R²D Supplement to Addendum 237 — Common Response and Radial Node"
author: "Josh E. Baker"
date: "2026-12-28"
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: false
source_type: "supplement"
parent_id: "addendum-237"
primitive_authority: false
source_format: "author_approved_markdown"
approval_date: "2026-12-28"
promotion_basis: "explicit_author_authorization_2026-12-28"
---

# Common Response and Radial Node

*Supplement to [Addendum 237](addendum-237-the-radial-form-of-an-atomic-orbital.md)*  
**Josh E. Baker** · December 28, 2026  
**Status:** Author-approved for canon publication

## S.1. The two angular orders of the second shell

**Proposition S.1.** In the class of comparisons (237.30) there exist smooth positive weights with the hydrogenic ground profile and the hydrogenic responses of both $2s$ and $2p$ for which the positive node of $2s$ differs from $2a$.

**Proof.** Write $x=r/a$, $w=x^2e^{-2x}$ and $R=e^{-x}f$. In these units give the two angular orders the same weight $h$. The regular radial comparison and its quadratic form in $L^2(w\,dx)$ are

$$
\begin{aligned}
\mathcal A_\ell(h)f&=-\frac{1}{w}(whf')'+\frac{\ell(\ell+1)}{x^2}hf,\\
\mathcal E_\ell(h;f)&=\int_0^\infty wh\left(|f'|^2+\frac{\ell(\ell+1)}{x^2}|f|^2\right)dx .
\end{aligned}
\qquad (S.1)
$$

The constant factor at order zero has response zero for every $h$. The form is nonnegative. At $h=1$, the next radial factor at order zero and the lowest at order one are respectively

$$
u=(1-x/2)e^{x/2},\qquad v=xe^{x/2},\qquad
\lambda_s=\lambda_p=3/4 .
\qquad (S.2)
$$

Substitution verifies both equations. Each eigenvalue is simple and isolated within its own radial problem. Keep the angular orders separate and put

$$
h=1+\varepsilon e^{-x}+\theta e^{-2x} .
\qquad (S.3)
$$

For $|\varepsilon|+|\theta|<1/2$ the form is bounded above and below by positive constant multiples of the unperturbed form. The closed forms have a common domain in each order and depend analytically on the parameters. The simple isolated eigenvalues therefore continue analytically near the origin [1].

Differentiating the eigenvalue equation against the original factor gives $\dot\lambda=\mathcal E_\ell(\dot h;f)/\int_0^\infty w|f|^2\,dx$. The squared norms of $u$ and $v$ are $2$ and $24$. Integrating the exponential terms gives

$$
\begin{array}{c|ccc}
\dot h & \dot\lambda_s & \dot\lambda_p & \dot\lambda_s-\dot\lambda_p\\ \hline
e^{-x}  &3/128 &7/128  &-1/32\\
e^{-2x} &1/324 &13/972 &-5/486
\end{array}
\qquad (S.4)
$$

## S.2. Displacement at a fixed common response

The last entry of (S.4) is nonzero. The implicit function theorem gives a local curve $\theta(\varepsilon)$ through zero along which $\lambda_s=\lambda_p$ holds exactly. Differentiation at zero gives

$$
\theta'(0)=-\frac{243}{80},\qquad
p(x)=\dot h=e^{-x}-\frac{243}{80}e^{-2x},\qquad
\dot\lambda_s=\dot\lambda_p=\frac9{640}.
\qquad (S.5)
$$

Let $u_\varepsilon$ be the continued regular order-zero factor. Its simple zero at $x=2$ continues differentiably to a zero $x_*(\varepsilon)$ by local regularity of the differential equation and the implicit function theorem. Write $U=\dot u$ at $\varepsilon=0$. Differentiate the equation for $u_\varepsilon$, multiply by $wu$ and subtract the original equation multiplied by $wU$. This gives

$$
\frac{d}{dx}\big[w(Uu'-uU'-upu')\big]
+w\big[p(u')^2-(9/640)u^2\big]=0 .
\qquad (S.6)
$$

At zero the regular solution and its variation give a vanishing boundary term. At the other end $u(2)=0$ and $U(2)=-u'(2)x_*'(0)$. Integration yields

$$
\begin{aligned}
x_*'(0)&=\frac{\int_0^2 w\left[p(u')^2-(9/640)u^2\right]dx}
 {w(2)u'(2)^2}\\
&=\frac{63-515e^{-2}+690e^{-4}}{320}>0 .
\end{aligned}
\qquad (S.7)
$$

Indeed $e^{-2}<1/7$ and $63-515z+690z^2$ decreases to a positive value on $0\leq z\leq1/7$. Finally replace $h$ on this curve by $3h/(4\lambda_s)$. This multiplies both responses by the same constant and leaves the eigenfunctions unchanged. Both responses are now $3/4$ and the node has moved. $\square$

The ground expression and the two specified responses leave the positions of radial nodes underdetermined within (S.1). The construction leaves the higher responses free. Theorem 237.7 instead requires preservation of the radial change itself across angular orders.

## Reference and verification

[1] T. Kato, *Perturbation Theory for Linear Operators*, second edition, Springer (1976), Ch. VII, §§1 and 4.

The accompanying script `check_doublet.py` verifies the substitutions, integrals and boundary identity (S.6) symbolically. The analytic perturbation argument is given here.
