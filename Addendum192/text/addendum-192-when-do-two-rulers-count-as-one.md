---
r2d_id: "addendum-192"
title: "R²D Addendum 192 — When Do Two Rulers Count as One?"
subtitle: "Recursive replacement, complementary calibration, and the gravitational factor of four"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 192
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-23"
revision_date: "2026-12-23"
canon_revision: "2026-09-25"
approval_date: "2026-12-23"
promotion_basis: "explicit_author_authorization_2026-12-23"
---

**Josh E. Baker** · December 23, 2026  
**Status** Author-approved for canon publication

**I have two rulers of exactly the same length. Can I replace either with the other before I make my next measurement?**

In [Addendum 190](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) I reversed a return and held the reference fixed. Here I hold the receiving boundary's answer fixed and ask which answers change when I replace the ones with One.

## 192.1 Which of the thirty reversed?

In Section 190.1 I turned on two of four switches at each of three returns. Each switch had to be on at least once and off at least once. The two switches that appeared twice identified the direction. Fifteen triples realize 12. Fifteen realize 34. I first distinguish the two directions. I then permit both directions to realize One.

Choose a triple from the first fifteen. Can a triple from the other fifteen take its place without changing the result? The first reading says no. The receiving reading says yes.

| Proposed substitution | First reading | Receiving reading |
|:---|:---:|:---:|
| Within 12 | Yes | Yes |
| Within 34 | Yes | Yes |
| From 12 to 34 | No | Yes |
| From 34 to 12 | No | Yes |

I have reversed none of the thirty triples. I have reversed the answer to a question about each of $2(15)(15)=450$ ordered substitutions.

**Lemma.** Let $X$ be a reading on a finite domain and let $Y=f(X)$. Write $C_X(i)$ for the set of realizations that can replace realization $i$ without changing $X$. Then $C_X(i)\subseteq C_Y(i)$. For a further reading $Z=h(Y)$, the new substitutes satisfy

$$
C_Z(i)\setminus C_X(i)
=\big(C_Y(i)\setminus C_X(i)\big)
\sqcup\big(C_Z(i)\setminus C_Y(i)\big).
\qquad (192.1)
$$

**Proof.** If $X(j)=X(i)$, applying $f$ gives $Y(j)=Y(i)$. Apply the same argument to $h$. Each new substitute belongs to exactly one of the two differences on the right. $\square$

The enclosing relationship determines which substitutions preserve the occurrence. The table records that permission. No triple has to follow a path into another triple.

## 192.2 Can I give each new substitution a fixed weight?

Give each of $N>0$ realizations one place and keep that domain fixed. Include $i$ among its own substitutes. Write $w_i=|C_X(i)|$ and $v_i=|C_Y(i)|$. By [Addendum 189, Section 189.3](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-189-entropy-as-squared-length.html#a-distance-calculated-by-counting-substitutions), the mean increase of log multiplicity within the classes is

$$
L(X,Y)=\frac1N\sum_i\ln\frac{v_i}{w_i}=H(X)-H(Y).
\qquad (192.2)
$$

In Section 192.1 I gained $\ln 2$ within each class and lost $\ln 2$ from the reading. The enclosing domain still contains thirty realizations.

Each new substitution entered the count once. I might therefore try to assign it a contribution that it carries into every enclosing comparison. Three realizations settle this question.

**Theorem 192.1.** Starting from three separately identified realizations, no fixed assignment of real weights to the six ordered substitutions between different realizations gives $N L(X,Y)$ by addition for every grouping $Y$.

**Proof.** Start each row of the following table with the same three singletons. Commas separate the receiving classes.

| Receiving classes | Newly permitted ordered substitutions | $N L$ |
|:---|:---|---:|
| $ab,c$ | $a\to b,\ b\to a$ | $2\ln 2$ |
| $ac,b$ | $a\to c,\ c\to a$ | $2\ln 2$ |
| $bc,a$ | $b\to c,\ c\to b$ | $2\ln 2$ |
| $abc$ | All six | $3\ln 3$ |

The first three rows together contain each of the six substitutions exactly once. Adding their weights would make the last row worth $6\ln 2=\ln 64$. Its count gives $3\ln 3=\ln 27$. The contradiction holds even if I give opposite substitutions different weights. $\square$

The first three rows are alternative groupings. I cannot realize them in succession by continuing to combine classes. After I combine $a$ with $b$, admitting $c$ to the class of $a$ admits it to the class of $b$ as well.

**What a substitution contributes depends on what can already replace what.**

## 192.3 A comparison that changes once

I can retain the exact logarithmic measure by changing what I ask. At each realization I count its substitutes and ask, for $j=1,\ldots,N-1$, “Are there more than $j$?”

For a class of size $w$ I mark yes by $+1$ and no by $-1$. I give the question at $j$ the weight of the change from $j$ substitutes to $j+1$.

$$
\sigma_w(j)=
\begin{cases}
+1 & j<w,\\
-1 & j\geq w,
\end{cases}
\qquad
\lambda_j=\ln\frac{j+1}{j}.
\qquad (192.3)
$$

These signs name answers. I have yet to assign a physical length to either answer.

**Theorem 192.2.** When a class grows from $w$ to $v\geq w$, exactly the questions $w\leq j<v$ change. Each changes from disagreement with the receiving answer to agreement. Their total weight is

$$
\boxed{\sum_{j=w}^{v-1}\lambda_j=\ln\frac vw.}
\qquad (192.4)
$$

Along any succession of nested readings each question at each realization changes at most once.

**Proof.** Below $w$ both readings say yes. At or above $v$ both say no. Between them the first says no and the receiving reading says yes. The factors $(j+1)/j$ telescope. A further increase from $v$ to $z$ changes the questions $v\leq j<z$. These are precisely the remaining questions in the direct increase from $w$ to $z$. $\square$

Take sixty realizations in four classes of fifteen. Combine them in pairs and then combine the two remaining classes. I count the new ordered pairs on the whole domain and list the questions that change at each realization.

| Size of class | New ordered pairs | Changed questions | Weight per realization |
|:---:|---:|:---:|---:|
| $15\to30$ | 900 | 15 through 29 | $\ln 2$ |
| $30\to60$ | 1,800 | 30 through 59 | $\ln 2$ |

Each step doubles the multiplicity. The second step admits twice as many new substitutions. The two sets of questions have equal total weight.

If I reverse the same pair of signs twice I recover the original score. Here the second doubling has an entirely new set of answers to change. The questions preserve the sizes of the classes. I still need the substitutions of Section 192.1 to identify their members.

## 192.4 Holding the receiving answer fixed

[Addendum 52, Sections 38–42](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-052-count-to-space-calibration-occurs-before-g.html#their-product-is-independent-of-the-selected-recurrence) gives two length calibrations for the same recurrence. I write $q$ for the reduced recurrence length, $g$ for the gravitational length of the corresponding energetic reading and $U$ for their product.

$$
q=\frac{c}{\omega},\qquad
g=\frac{G\hbar\omega}{c^4},\qquad
U=qg=\frac{G\hbar}{c^3}=\ell_P^2.
\qquad (192.5)
$$

I now specify a comparison. Give the first answer the signed length $q\sigma_w(j)$. Give the receiving answer $g\sigma_v(j)$ and hold it fixed. Let $J(a,b)$ be a real score for the two signed readings. At a single realization I measure

$$
\begin{aligned}
D_J(w,v)=\sum_{j=1}^{N-1}\lambda_j\big[&
J(q\sigma_v(j),g\sigma_v(j))\\
&-J(q\sigma_w(j),g\sigma_v(j))\big].
\end{aligned}
\qquad (192.6)
$$

Let $\overline D_J$ be the mean over the $N$ realizations. I have chosen which ruler to apply to each answer. Whether the horizon reads $\overline D_J$ as an area change requires a physical identification.

**Theorem 192.3.** For every joint score $J$ and every $Y=f(X)$ on this domain,

$$
\boxed{\overline D_J=\big[J(q,g)-J(-q,g)\big]L(X,Y).}
\qquad (192.7)
$$

The mean changes add through successive nested readings when $J,q,g$ are held fixed.

**Proof.** At an unchanged question the same score occurs twice. At a changed question the two arguments go from $(-q,g)$ to $(q,g)$. Theorem 192.2 gives the total weight at that realization. Average and use (192.2). The entropy differences telescope through an intermediate reading. $\square$

In the four-realization example of Section 189.1, $(a,b,c,c)$ becomes $(u,u,v,v)$. Only the first two realizations change their answer at $j=1$. The mean is half the response to a doubling. A receiving class formed from earlier classes of different sizes can also contain different individual changes. The mean in (192.7) does not assert their equality.

## 192.5 Three settings of the two rulers

Suppose I can add the two signed lengths on one scale and read the square of the sum. I have then chosen $J(a,b)=(a+b)^2$. On a changed question I obtain

$$
(q+g)^2-(-q+g)^2=4qg=4U.
\qquad (192.8)
$$

In Section 192.3 I supplied opposite signs for the two possible answers. Can the same change of sign be required by the scalar comparison itself?

**Theorem 192.4.** Fix two pairs of real marks $(x_0,y_0)$ and $(x_1,y_1)$. Let $q,g>0$. Suppose the same positive difference

$$
D(q,g)=(qx_1+gy_1)^2-(qx_0+gy_0)^2
\qquad (192.9)
$$

is obtained at $(q,g)$, $(2q,g/2)$ and $(q/2,2g)$. Then both marks retain their magnitudes and their relative orientation changes from opposition to agreement.

$$
x_1^2=x_0^2,\qquad y_1^2=y_0^2,\qquad
x_1y_1=-x_0y_0>0.
\qquad (192.10)
$$

If $x_0^2=y_0^2=s$, the difference is $4Us$.

**Proof.** Write $a=q^2(x_1^2-x_0^2)$ and $b=g^2(y_1^2-y_0^2)$. The remaining term $2qg(x_1y_1-x_0y_0)$ has the same value in all three comparisons. Subtract the first difference from the second and third. I obtain $4a=b$ and $4b=a$. Thus $a=b=0$. The two products have equal magnitude. A positive difference now requires $x_0y_0<0<x_1y_1$. The difference is therefore $D=4qg\,x_1y_1$. For the common squared magnitude $s$, $x_1y_1=s$. $\square$

Two of these settings can agree without a reversal. Put $(x_0,y_0)=(1,2)$ and $(x_1,y_1)=(2,4)$. In common length units, the settings $(1,1)$ and $(2,1/2)$ both give 27. The third, $(1/2,2)$, gives $243/4$.

The marks in (192.9) stay fixed while I change the calibrations. If I instead follow the rulers themselves through a frequency change, $\Delta\ln q+\Delta\ln g=0$. Reversing only one of those two changes preserves the relation only when both vanish.

## 192.6 Subtract one unit from each

At the crossover in Section 52.47, $q=g=\ell_P$. Write $P=\ell_P$ so that $P^2=U$. I can present one length in either of two ways, $(P,0)$ and $(0,P)$. I require the separate readings to have their usual squared scores,

$$
J(a,0)=a^2,\qquad J(0,b)=b^2.
\qquad (192.11)
$$

Both presentations give $P^2$. Now subtract $P$ from the first entry of each. I use the same operation even if the first entry was initially zero.

| Presentation | Initial score | After adding $(-P,0)$ | Final score |
|:---:|:---:|:---:|:---:|
| $(P,0)$ | $P^2$ | $(0,0)$ | $0$ |
| $(0,P)$ | $P^2$ | $(-P,P)$ | $R_0$ |

Here $R_0=J(-P,P)$. If the operation is permitted, the opening lemma of Addendum 190 requires $R_0=0$ for these two presentations to constitute One under this comparison. A common zero gives $J(0,0)=0$. The subtraction tests the additional equality $J(-P,P)=J(0,0)$.

**Theorem 192.5.** Suppose the mean over the two relative orientations at the crossover preserves the sum of the separate scores,

$$
\frac{J(P,P)+J(-P,P)}{2}=2P^2.
\qquad (192.12)
$$

At the crossover, let $\gamma$ be the coefficient of $L(X,Y)$ in (192.7) measured in units of $P^2$. Then

$$
\boxed{\gamma=\frac{J(P,P)-J(-P,P)}{P^2}
=4-\frac{2R_0}{P^2}.}
\qquad (192.13)
$$

For nonnegative scores $\gamma\leq4$. Equality holds exactly when the two presentations give equal responses to the subtraction.

**Proof.** Subtract twice the opposed score from the sum in (192.12). The two initial scores in the table are equal, so the changes agree precisely when the final scores agree. $\square$

Equation (192.12) is a requirement on how I pool the two readings. The equality of the two lengths in Addendum 52 supplies neither that requirement nor the permission to make the subtraction.

## 192.7 Two and four from the same change of answer

Give each question four comparison positions. At each position I square either the sum or the difference of the two signed lengths. First use the sum at all four positions. Then use the sum at three positions and the difference at one. Retain the mean in each experiment.

At the crossover the four scores, in units of $U$, are

| Positions using the sum | In opposition | In agreement | Change of mean |
|:---:|:---:|:---:|:---:|
| Four | $0,0,0,0$ | $4,4,4,4$ | 4 |
| Three | $0,0,0,4$ | $4,4,4,0$ | 2 |

Every question that changed its answer in Section 192.3 still changes it. In the second experiment the fourth position loses what each of the other three gains.

The following family includes both experiments. For $0\leq\rho\leq1$, put

$$
\begin{aligned}
J_\rho(a,b)
&=\frac{1+\rho}{2}(a+b)^2+\frac{1-\rho}{2}(a-b)^2\\
&=a^2+b^2+2\rho ab.
\end{aligned}
\qquad (192.14)
$$

The first experiment has $\rho=1$. The second has $\rho=1/2$. Each score is nonnegative. Exchanging the readings or reversing them together leaves the score unchanged. Both separate calibrations are preserved. The mean over relative orientations is $a^2+b^2$.

At any selected frequency the two lengths belong to the same recurrence. Thus

$$
J_\rho(q,g)-J_\rho(-q,g)=4\rho U,\qquad
J_\rho(-P,P)=2(1-\rho)P^2.
\qquad (192.15)
$$

Theorem 192.3 therefore gives $4\rho U L(X,Y)$. Both experiments compose through successive replacements. For the thirty realizations of Section 192.1, each realization gives the same change as every other realization in its experiment. The first experiment gives $4U\ln 2$ and the second gives $2U\ln 2$.

**The scalar theorem applies at an individual position.** If I insist that every position give a positive increase, the fourth position in the second experiment fails. If I retain only the mean, that experiment gives a positive increase on every changed question. Which comparison has to survive is an enclosing decision.

## 192.8 When does one subtraction settle every comparison?

In [Addendum 185](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html#what-counts-as-the-same-position) two positions on a wheel could give the same answer at one cut and separate at the next. Here I let both presentations of a length undergo any common addition $(u,v)$. They constitute One for all such comparisons precisely when

$$
J(P+u,v)=J(u,P+v)\quad\text{for every real }u,v.
\qquad (192.16)
$$

Can the one subtraction in Section 192.6 settle (192.16)? I first determine how much freedom is left in the joint reading.

**Theorem 192.6.** Let $P>0$. Suppose $J$ satisfies (192.11), is unchanged by simultaneous reversal and obeys

$$
J(ta,tb)=t^2 J(a,b)\quad(t>0).
\qquad (192.17)
$$

For every positive $q,g$ with $qg=P^2$, require that the equally weighted mean preserve the sum of the separate scores and that the difference be independent of the selected recurrence. Write the difference as $\gamma P^2$. Thus

$$
\begin{aligned}
J(q,g)+J(-q,g)&=2(q^2+g^2),\\
J(q,g)-J(-q,g)&=\gamma P^2.
\end{aligned}
\qquad (192.18)
$$

These requirements hold exactly for

$$
\boxed{J(a,b)=a^2+b^2+2\rho ab,\qquad \rho=\gamma/4.}
\qquad (192.19)
$$

If the opposed score at crossover and the increase are nonnegative, then $0\leq\rho\leq1$.

**Proof.** The sum and difference in (192.18) determine $J(q,g)$ and $J(-q,g)$. They are the two values of (192.19) since $qg=P^2$. Given any $x,y>0$, take $t=P/\sqrt{xy}$. The pair $(tx,ty)$ has product $P^2$. Apply (192.17) to recover both $J(x,y)$ and $J(-x,y)$. Simultaneous reversal supplies the other two sign choices. Equation (192.11) supplies both axes. Substitution proves the converse. The bounds follow from (192.15). $\square$

I used the square under a common change of scale. I did not prescribe a polynomial for $J$ or an angle between the two readings. The two calibrated orientations determine the entire joint score once that scaling is required.

## 192.9 The next comparison

**Corollary 192.1.** Under the hypotheses of Theorem 192.6 the following four statements are equivalent.

1. The two presentations agree after the common subtraction $(-P,0)$.
2. They agree after every common addition $(u,v)$.
3. The joint score is $J(a,b)=(a+b)^2$ for every pair of signed readings.
4. The coefficient $\gamma$ is four.

**Proof.** Agreement after the subtraction gives $J(-P,P)=0$. Equation (192.13) gives $\gamma=4$. Theorem 192.6 then gives $\rho=1$ and the square of the sum. Adding either unit to the same two entries now gives $(P+u+v)^2$. Agreement under every addition includes the stated subtraction. $\square$

I can test the necessity of the common scaling in (192.17) by making a comparison that passes every calibrated pair in (192.18) with $\gamma=4$.

Measure lengths in units of $P$ and scores in units of $P^2$. Set

$$
r(a,b)=\frac{1}{1+(|ab|-1)^2},\qquad
K(a,b)=a^2+b^2+2r(a,b)ab.
\qquad (192.20)
$$

This score is nonnegative, has the same separate calibrations and preserves the same mean over relative orientations. Whenever $|ab|=1$, $r=1$. The two presentations therefore pass the subtraction test. Now add two units to the first entry of both presentations.

| Common addition | From $(1,0)$ | Score | From $(0,1)$ | Score |
|:---:|:---:|---:|:---:|---:|
| $(-1,0)$ | $(0,0)$ | 0 | $(-1,1)$ | 0 |
| $(2,0)$ | $(3,0)$ | 9 | $(2,1)$ | 7 |

At $(2,1)$ the coefficient $r$ has fallen to $1/2$. I can see the failure of (192.17) directly. Doubling both entries of $(-1,1)$ takes its score from zero to $36/5$.

**One subtraction fixes the coefficient under the balanced comparison.** Extending that result to every common addition uses the additional relationship between scales. The table gives a pair of rulers whose measured difference vanishes in the first test and reappears in the second.

## 192.10 Area before radius

Return to the fifteen realizations of 12 and the fifteen of 34. I can count the 450 new ordered substitutions. I can count the questions that change once. I can determine the weight $\ln 2$ before I give any answer a physical length.

I can then apply the two complementary length calibrations of one recurrence. Their product is $\ell_P^2$. At the crossover their lengths agree. If I double the frequency, one becomes $\ell_P/2$ and the other becomes $2\ell_P$. Whether the receiving boundary can still distinguish their roles depends on the comparisons that remain available there.

**Corollary 192.2.** Take $P=\ell_P$ and positive $q,g$ with $qg=P^2$. Suppose the mean at the crossover satisfies (192.12) and the chosen recurrence gives the same difference, $J(q,g)-J(-q,g)=J(P,P)-J(-P,P)$. Let every class size double on a fixed nonempty domain. Identify the area change with the mean in (192.7), counted once. Then

$$
\boxed{\Delta A_{\times2}=4\ell_P^2\ln 2
\quad\Longleftrightarrow\quad J(-\ell_P,\ell_P)=0.}
\qquad (192.21)
$$

**Proof.** Every ratio in (192.2) is two. By (192.7), the area change is $[J(P,P)-J(-P,P)]\ln 2$. The sum of those two scores is $4P^2$. Since $\ln 2>0$, their difference gives the required coefficient exactly when the opposed score vanishes. $\square$

I used common scaling in Corollary 192.1 to extend one subtraction to every common addition. The area result needs only the two comparisons just stated once I identify the area change with the mean score change.

In Section 190.9 I used two physical responses referred to the same clock. Here the independent physical question is whether the gravitational horizon admits the signed comparison and allows the two presentations to replace one another under it. I have specified the mathematical consequence of that identification. The count alone leaves the two experiments of Section 192.7 available.

[Part III, Sections 9.14–9.17](https://r2dscience.github.io/r2d-canon-publication/canon/part-iii.html#area-is-the-surviving-gravitational-distinguishability) identifies area as the surviving gravitational reading of distinguishability. A law for area increments also leaves the absolute entropy reference to be fixed. I have used no areal radius in deciding which realizations count together.

**Two rulers can have equal length and remain distinguishable. They count as One for a given reading when the enclosing relationship permits me to replace either with the other without changing the result of any permitted comparison.**

### Sources and formal verification

The linked sections of the R²D canon supply the count and the physical calibrations. The accompanying Lean project verifies the opening lemma, Theorems 192.1–192.6, both corollaries and the counterexamples. The proof guide identifies the hypotheses of each result. The gravitational identification in Corollary 192.2 enters explicitly as a hypothesis.
