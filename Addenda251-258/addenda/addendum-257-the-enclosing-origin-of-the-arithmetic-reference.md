---
r2d_id: "addendum-257"
title: "R²D Addendum 257 — The Enclosing Origin of the Arithmetic Reference"
subtitle: "What two multiplicities can establish for each other"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 257
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-30"
promotion_basis: "explicit_author_authorization_2026-12-30"
date: "2026-12-30"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 30, 2026

**Status** Author-approved for canon publication

## Abstract

Two readings are 6 and 24. Double the first and halve the second. Both read 12. Express the original pair in a different unit, 60 and 240. The same replacement brings both to 120. The balancing factor remained two while the common reading changed tenfold.

What could the two enclosing multiplicities establish for each other before either had a numerical label? We will recover the scale ratio by counting successful replacements in opposite directions. The experiment needs a shared rule for success. It also matters which returns the enclosure admits.

![The exchange compares 6 and 24 at a common reading of 12. Both sides contribute the same factor.](figures/Addenda251-258/257-balance.png)

## 257.1 What survives exchange?

Addendum 224 tests two rational changes $a/b$ and $c/d$ by applying them to a balanced pair of positive counts, exchanging the two readings, then applying the same changes again.

$$
(bd,bd)\longrightarrow(ad,bc)\longrightarrow(bc,ad)
\longrightarrow(ac,ac).
$$

If the report is preserved throughout and separates different balanced counts, $bd=ac$. The two factors are reciprocal. A report that saturates can miss a change of balanced count, as Addendum 225 shows. Here we study pairs on which the reciprocal law holds.

Write the trial as $(x,y)\mapsto(qx,y/q)$ for positive readings. Its product is $xy$. The unique positive factor that balances the pair and the resulting common reading are

$$
q_*=\sqrt{y/x},\qquad B=\sqrt{xy}.
$$

The distinction between $q_*$ and $B$ is essential. One identifies the required change, the other a reading in the chosen units. In units of $B$, the pair reads $(1/q_*,q_*)$.

Suppose every positive rational factor is available. Asking whether the two results are unequal gives the same answer at every trial for both $(1,2)$ and $(1,3)$. Neither 2 nor 3 is a rational square. Yet the balancing factors differ. A sharper comparison must retain something about the approach to agreement.

## 257.2 Two endpoints of a single experiment

Fix a yes-or-no test $P$ on pairs of readings. Require $P(a,b)=P(b,a)$. Use exactly the same test after every reciprocal change. Suppose the set of successful real factors

$$
O=\{q>0:P(qx,y/q)\}
$$

is nonempty, open and bounded away from zero and infinity. It may have gaps. The observer sees only trials at positive rational factors.

**Theorem 257.1.** Let $L,H$ be the infimum and supremum of the successful rational factors. Then

$$
\frac yx=LH,\qquad q_*=\sqrt{LH}.
$$

**Proof.** Put $R=y/x$. The transformation $q\mapsto R/q$ exchanges the two resulting readings. Thus it preserves $O$. It reverses order and is its own inverse. If $l$ is the lower endpoint of $O$, then $R/l$ is an upper bound. A smaller upper bound would give a larger lower bound by reflection. Hence $R/l$ is the upper endpoint. Openness and density give the same two endpoints on the rational trials. Multiplying proves the result. $\square$

For $(1,2)$ accept when the larger result is strictly less than twice the smaller. The successful factors satisfy $1<q<2$. The endpoints recover the exact ratio even though no rational change balances the pair. Enumerating rational trials and retaining the extreme successes gives a convergent procedure. A finite sample generally cannot certify that a more distant interval of successes has been excluded.

## 257.3 How can the trials acquire labels?

Suppose the positive operations are initially unlabelled. The enclosure can compose them, repeat them, and apply quotients as reciprocal changes to one marked pair. Write $P(G)$ for the resulting report. Test distinct positive operations $U,V$ by asking whether

$$
\forall k\ge1\quad\exists n\ge k\quad\exists W\quad P(WU^nV^{-n}).
$$

In the full positive integer action this test recovers the strict order. To see this, let $a,b$ be the hidden factors of $U,V$ and choose $z\in O$. If $a<b$, a positive integer nearest $z(b/a)^n$ supplies a compensator for large $n$. Its trial factor tends to $z$. If $a>b$, even the identity compensator eventually overshoots the upper endpoint.

This proves necessity in that action. In an unknown family, check that the relation actually gives the order of Addendum 256, including finite predecessor counts and compatibility with composition. Check local survival and the binary exchange criterion there, or the binary and ternary criteria in every background. The result is a multiplicative enumeration by

$$
N(U)=1+\#\{V:V\prec U\}.
$$

Quotients receive all positive rational labels $N(U)/N(V)$. The enumeration fixes an internal scale. A further test checks whether the reports in these coordinates admit the symmetric open realization used above.

Let $A$ and $D$ be the accepted and rejected positive rationals. Require $0<L=\inf A<H=\sup A<\infty$ and $A\subset (L,H)$. Set $R=LH$ and $\sigma(q)=R/q$. For an open symmetric realization containing balance, the precise further requirement is

$$
(A\cup\{\sqrt R\})\cap\overline{D\cup\sigma(D)}=\varnothing.
$$

Necessity follows because the closed complement of the real success set contains both rejection sets. Conversely take $O=(L,H)\setminus\overline{D\cup\sigma(D)}$. The reflection is a homeomorphism preserving this interval and interchanging the two rejection sets. Thus $O$ is open, symmetric, contains balance and realizes every rational report. Use the normalized pair $(1/\sqrt R,\sqrt R)$. At trial $q$, the first result determines $q$ and exchange sends it to $R/q$, so this is a test of the pair itself.

## 257.4 The reference as a ratio of multiplicities

Fix $U$ with $m=N(U)$. Count distinct positive returns $V$ passing the same test in each direction.

$$
W_+(U)=\#\{V:P(V/U)\},\qquad
W_-(U)=\#\{V:P(U/V)\}.
$$

In each case the enclosure specifies the compatible set before any count is taken. The direction of the comparison determines which returns belong to it.

**Theorem 257.2.** In the integer representation above, assume the boundary of $O$ has length zero. Then

$$
\lim_{N(U)\to\infty}\frac{W_+(U)}{W_-(U)}=R.
$$

**Proof.** The forward comparison counts grid points $j/m$ in $O$. The reverse counts them in $O^{-1}=\{1/q:q\in O\}$. Exchange gives $O^{-1}=O/R$. The two indicator functions are Riemann integrable by the boundary condition. The counts divided by $m$ therefore tend to $|O|$ and $|O|/R$, respectively. Both lengths are positive. Division gives the result. $\square$

The logarithmic difference of the two multiplicities tends to $\log R$. If the boundary condition is unavailable, count **all** positions up to the last success in each direction, including intervening failures. These counts divided by $m$ tend to $H$ and $1/L$. Every neighborhood just below either endpoint contains an open interval of successes that every sufficiently fine grid meets. Their ratio again tends to $LH$.

**A finite precision result.** For $O=(1,k)$ with integer $k\ge2$, the forward count $F$ and reverse count $G$ satisfy

$$
F=km-1-m,\qquad G=m-1-\lfloor m/k\rfloor .
$$

The tests are $m<j<km$ and $m/k<j<m$. Subtraction gives

$$
F-kG=k-1-(m\bmod k).
$$

For every positive integer $e$, taking $m\ge2(ek+1)$ guarantees $G\ge m/2-1\ge ek$. Hence $0\le F/G-k<1/e$. This explicit precision guarantee uses the specified shape of the success region.

Return to 6 and 24. Accept when the larger trial reading is less than four times the smaller. Then $O=(1,4)$. At $m=100$ the two counts are 299 and 74. At $m=1000$ they are 2999 and 749. The ratio approaches four and its square root approaches two. Neither count measures the total microstates available to the enclosure.

## 257.5 Which arithmetic has been recovered?

Admit only squares as positive returns in the same ambient experiment. Fix $m^2$. The forward and reverse choices of $j^2$ now satisfy $m<j<2m$ and $m/2<j<m$. The count ratio tends to two. The ambient pair still has ratio four.

The integer enumeration of this restricted family sends $j^2$ to $j$ and respects products. It passes the interval test. More generally, raising every reading and factor to a common positive integer power and transporting the acceptance set by the same map preserves all reports. This changes the ambient ratio to the corresponding power. **The counts determine the scale of the admitted returns.** Relating it to a larger arithmetic requires an identification of how those returns act there.

## 257.6 A comparison at fixed arithmetic resolution

There is a second way to measure a multiplier when the arithmetic system supplies a quantitative probe. Write $X_t$ for an orbit with $T_aX_t=X_{t+a}$. Suppose a positive observed loss obeys

$$
c\min(1,e^t)\le L(X_t)\le C\min(1,e^t),\qquad 0<c\le C.
$$

Then for $n\ge1$,

$$
\left|\frac1n\log\frac{L(T_a^nX_t)}{L(T_a^{-n}X_t)}-a\right|
\le\frac{|t|+\log(C/c)}n.
$$

Indeed $\log L(X_t)=\min(0,t)+b(t)$ with $\log c\le b(t)\le\log C$. Splitting at $t=\pm|u|$ gives $|\min(0,t+u)-\min(0,t-u)-u|\le|t|$. Set $u=na$ and divide by $n$. Taking the $n$th root of the observed ratio recovers $e^a$ in the limit.

Here is one application under explicit arithmetic hypotheses. For an orbit pair separated by one prime shift $\log p$, let $D>0$ be the constant generic distance and $d_v(t)$ the distance at depth $v>0$. Assume $0\le d_v\le D$, both $d_v$ and $v(D-d_v)$ nondecreasing in $v$, and $v(D-d_v)\le M e^t$. Suppose the uniform congruence gives $d_{v_0}(t)\le D/4$ at $v_0=\lambda e^t\log p$ for a fixed prime and fixed $\lambda>0$. For $v\le v_0$ use the first monotonicity, and for $v\ge v_0$ use the second. Together they give

$$
\frac{3D}{4}\min(1,v_0/v)\le D-d_v(t)\le\min(D,M e^t/v).
$$

Thus one fixed depth supplies the required loss law. These are assumptions on the arithmetic realization of the comparison.

A first section slot also suffices under the following conditions. Let $r$ be the common rank and let the rank deficit of the slot be

$$
r-b_t(1)=\inf_{Y\le X_t}\{h(Y)+r-r(Y)\}.
$$

Assume nonnegative height, $h(0)=0$, $h(X_t)\le C_h e^t$ and $r>0$. Suppose there are constants $\eta,\beta>0$ such that every admissible $Y$ losing at most $\eta$ of rank has $h(Y)\ge\beta e^t$. Larger rank loss costs at least $\eta$ directly. Testing $Y=0,X_t$ gives the upper bound. Consequently

$$
\min(\beta e^t,\eta)\le r-b_t(1)\le\min(C_h e^t,r).
$$

**Why large subobjects must pay a cost under a prime comparison.** Put $Z=X_{t-\log p}$ and $v=\lambda e^t(\log p)/p$. Suppose arbitrarily large primes admit the preceding congruence with the same $\lambda$ and with $D\ge\delta>0$. Define $J_v(A,B)$ as $v/2$ times the loss of distance of the pair at depth $v$. The one-step-earlier congruence gives $J_v(Z,X_t)\ge\delta v/4$. Assume the local comparison rules

$$
J_v(Z,X_t)-v(r-r(Y))\le J_v(Z,Y)\le h(Z)+h(Y).
$$

The left inequality holds, for example, when $J_v(Z,Y)$ is $v$ times the join rank minus a length increasing with $Y$, with modular rank. Reducing $X_t$ to $Y$ then decreases the join rank by at most $r-r(Y)$ and cannot increase the subtracted length. The right inequality is an arithmetic height bound.

Choose $\eta=\delta/8$. When $r-r(Y)\le\eta$, the comparison yields

$$
h(Y)\ge\frac{\lambda\delta\log p/8-C_h}{p}\,e^t.
$$

Fixing one sufficiently large prime gives the required positive $\beta$. Under these hypotheses repeated observations of one slot recover the multiplier without a measured numerical height. The section and local comparison laws are inputs to this application.

## 257.7 Which One does the pair select?

Let a marked exchange $S$ reverse every multiplication, so $S(xq)=S(x)/q$, and let $S(a)=b$. Setting $q=x/a$ in the comparison starting at $a$ gives

$$
S(x)=ab/x.
$$

The exchange is an involution with unique positive fixed point $\sqrt{ab}$. On a logarithmic scale this is reflection about the midpoint. A common rescaling of both readings preserves their ratio and moves the midpoint by the same rescaling.

A marked pair determines a balanced unit relative to itself. The enclosing comparison must still specify which pair or exchange is retained. It must also specify the available tests. This leaves a concrete question for the absolute shtuka. Which of these choices can be recovered from the reference actually used in its construction? Addendum 258 studies the finite classification encoded by that reference.

## 257.8 Formal verification and sources

The Lean module `R2D.Addendum257` proves `recover_ratio`, `balance_factor`, `balance_square`, `common_rescale` and `marked_exchange` for an abstract positive scale with the displayed order and algebra rules. `count_formula` and `reverse_formula` count actual finite lists. `count_identity` and `directed_limit` prove the exact error identity and the all-precision theorem for $(1,k)$. `clipped_loss` and `marked_reversal` verify the log-error inequality and reversal on integer grids.

The density, open-set construction, Riemann-sum limit, real-variable estimates and arithmetic applications are arguments in the text. The arithmetic applications are conditional on the stated bounds.

The calibration argument continues [Addendum 224, §§4 and 6–9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-224-what-makes-a-return-a-clock.md) and [Addendum 225, §9](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-225-what-counts-the-returns.md). The arithmetic comparisons use the setting of Addenda 254–255. For the underlying proposal see [the theta family and action](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L11768-L11783) and [the section rules](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean#L12462-L12483).

[Lean source for Addendum 257](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/R2D/Addendum257.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/verification/verification.txt) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda251-258/pdf/R2D-Addendum-257.pdf)
