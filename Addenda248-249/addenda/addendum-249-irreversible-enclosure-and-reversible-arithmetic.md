---
r2d_id: "addendum-249"
title: "R²D Addendum 249 — Irreversible Enclosure and Reversible Arithmetic"
subtitle: "Which distinctions can return when the enclosing relationship changes"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 249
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

**A molecular switch can return to its starting state while a load remains higher.** The switch has completed a cycle. Restoring the switch alone leaves the displacement of the load intact. To specify an inverse we must first say which relationship it is required to restore.

If every permitted closure preserves or increases the same background count, a strict increase excludes an inverse at that boundary. A reversible arithmetic cycle can nevertheless survive in a distinction retained at that boundary. We give an exact test for this possibility on a finite relation of permitted replacements. It determines when an inverse can differ from the replacement and when their effects give the four-position arithmetic of [Addendum 248](addendum-248-arithmetic-reciprocity-before-numerical-multiplicity.md).

**A missing reverse passage and a distinguishable inverse are different mathematical statements.** The first concerns what can happen to the whole. The second requires an operation on some retained distinction that can be undone. Both statements can hold before a single permitted passage occurs.

## 249.1. The direction given by the enclosing One

Start with a specified requirement for continued replacement. Let $\mathcal S$ be the nonempty family of all permitted ways of meeting it. For each candidate compare the background before and after at the same receiving boundary, with one orientation and one unit.

Under [Part I, Postulate 5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L5101-L5144), an oriented representative closure satisfies

$$
\delta\Phi=\ln\frac{b^+}{b^-}
           =\ln\frac{\nu_H}{\nu_L}\geq 0.
\qquad (249.1)
$$

Here $\nu_H,\nu_L$ are the larger and smaller complete-leg occurrence counts. Exchanging their names cannot decide which end of a passage comes later. The enclosing orientation and the identification of the receiver enter separately, as in [Addendum 227](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-227-which-end-of-a-passage-is-later.md).

With an empty history we have no measured leg counts. We can still ask what **every** successful candidate would require. Under (249.1), all of them require strict growth precisely when none admits equality. [Addendum 231](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-231-when-must-the-background-increase.md) shows how an additional permitted comparison can change the answer without changing the observed result.

<!-- page -->

## 249.2. What an inverse would have to restore

Write $x\rightsquigarrow y$ when the enclosure admits a complete replacement from $x$ to $y$. For the present comparison suppose $b(y)\geq b(x)$ on every permitted step. A passage is any finite sequence of such steps. The inequality suffices for the following result.

**Theorem 249.1.** If $x\rightsquigarrow y$ and $b(y)>b(x)$, no permitted passage leads from $y$ back to $x$. Every passage restoring the complete background has constant background throughout.

**Proof.** Along a passage from $y$ to $z$ the inequalities compose. Hence $b(z)\geq b(y)>b(x)$. More generally, every intermediate value lies between the two endpoint values. When the endpoints agree, all the inequalities are equalities. $\square$

An equation can still be inverted. In a comparison that requires doubling, the previous count is obtained by halving the final count. Calculating that earlier value does not grant the receiver permission to halve its background on the next step.

The converse fails. Give two states the same background, permit the first to move to the second and require the second to stay there. The first cannot be restored, yet the background never rises. An excluded reversal alone supplies no measurement of occurrence loss.

## 249.3. The relationship that returns

Let $q(x)$ be the distinction retained by a specified comparison. Suppose the same reversible operation $P$ acts on its answers for every allowed step,

$$
x\rightsquigarrow y\quad\Longrightarrow\quad q(y)=P(q(x)).
\qquad (249.2)
$$

If $q$ determines the complete background, the first theorem excludes a return of $q$ along any passage containing a strict increase. A reading that leaves the background unresolved can behave differently.

For example, permit $(b,x)\mapsto(2b,Px)$ at every positive whole $b$. The background change is independent of $P$. On two binary marks one may preserve the marks, reverse the right mark, or advance by the paired rule of Addendum 248. The same growth then accompanies periods one, two and four. Keeping the paired rule and holding $b$ fixed gives the four-position cycle with reciprocal closure.

**Strict growth is neither necessary nor sufficient for a four-position reading of the marks.**

<!-- page -->

## 249.4. The finest reversible comparison

We can determine which reversible distinctions are available without first choosing $P$. Fix a finite set $X$ of possible cases at the same kind of cut. Every case admits a successor. Allow several successors, and specify the entire relation before choosing a path.

A classification on $X$ is an equivalence relation $\sim$. For all pairs of permitted steps require

$$
\boxed{
x\rightsquigarrow y,\quad x'\rightsquigarrow y'
\quad\Longrightarrow\quad
(x\sim x'\ \Longleftrightarrow\ y\sim y').
}
\qquad (249.3)
$$

The forward implication gives the same new answer for equal old answers, even when the enclosure allows different completions. The backward implication prevents distinct old answers from merging.

**Theorem 249.2.** There is a unique finest classification satisfying (249.3). Its classes carry a permutation. Every reading with one common reversible update is a function of these classes.

**Proof.** The classification identifying every case satisfies (249.3). Intersect all equivalence relations satisfying it. Two cases agree in this intersection exactly when they agree in every candidate. Both implications survive intersection. Write the resulting equivalence as $\sim_*$.

Choose any successor $y$ of $x$ and send the class of $x$ to the class of $y$. The forward implication makes the assignment independent of both choices. The backward implication makes it injective. A total injection of a finite set into itself is a permutation.

For any reading satisfying (249.2), equality of answers satisfies (249.3). Its classes are therefore unions of the classes of $\sim_*$. This proves the assertion. $\square$

**Corollary 249.1.** A common reversible update differing from its inverse on an attained answer exists precisely when some permitted passage

$$
x\rightsquigarrow y\rightsquigarrow z
\qquad\text{has}\qquad x\not\sim_* z.
\qquad (249.4)
$$

Indeed, $P$ differs from its inverse on an answer exactly when $P^2$ changes that answer. Two steps test this directly. If any reversible classification preserves the difference, so does the finest one.

On a finite table we can construct the intersection. Begin with one class per case. Merge destinations whenever sources agree and merge sources whenever destinations agree. Repeat until no classes change. Every merge is compulsory by (249.3), and on termination both implications hold. This gives the finest comparison. An instrument would additionally have to retain the relevant classes.

<!-- page -->

## 249.5. From the permitted relation to arithmetic reciprocity

A cycle of eight positions can admit a reading of period four. Requiring the finest permutation itself to have order four would miss that reading.

Instead, restrict the intersection in Theorem 249.2 to classifications also requiring

$$
x_0\rightsquigarrow x_1\rightsquigarrow x_2
\rightsquigarrow x_3\rightsquigarrow x_4
\quad\Longrightarrow\quad x_0\sim x_4.
\qquad (249.5)
$$

Denote the resulting equivalence by $\sim_4$. The constant reading still qualifies. In the merging procedure above we first join the endpoints of every four-step passage, then apply (249.3) until the classes stop changing. Condition (249.5) specifies what we are testing for. It makes no assertion about which differences survive.

**Theorem 249.3.** A common reversible reading with update of exact order four exists if and only if some two-step passage has endpoints distinguished by $\sim_4$.

**Proof.** The new intersection still satisfies (249.3) and (249.5). Its induced permutation obeys $P^4=E$. If some two-step passage has distinct endpoint classes, $P^2\ne E$, giving order four. Conversely, any order-four update changes some attained answer under its square. A two-step passage starting there exists by totality. Its ends differ in this reading, and consequently in the finer intersection. $\square$

Here and throughout, the permutation is taken on the answers actually attained by possible cases. One cannot supply a missing cycle by adding unused labels.

### The correspondence with Addendum 248

Use $R=P$ and $L=P^{-1}$. The transformations undo each other. They differ individually and their squares agree. Theorem 248.3 applies to their action on the classes. Even if some classes are fixed, the transformations have four distinct effects.

For each block length $a$ the resulting sign satisfies

$$
F(ab)=F(a)F(b),\qquad i^p=F(p)i\quad(p\text{ odd}).
\qquad (249.6)
$$

This gives a route from a branching table of permitted replacements to the character in Addendum 247. The decisive test is the separation of two endpoints.

For example, on a cycle of eight positions (249.5) identifies each position with the one opposite it. This leaves four classes. Advancing once permutes them and advancing twice still changes the class. On a cycle of six, the same test leaves just the even and odd classes. Two steps restore each, so there is no such sign from an order-four update.

<!-- page -->

## 249.6. A compulsory doubling that preserves no moving phase

Use the restricted renewal in [Addendum 232, §§3–4](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-232-what-must-a-fixed-area-distinguish.md#L64-L97). At a cut the required distinction is agreement or disagreement of the binary marks $s,i$. The available readings are $(i,j)$ and $d=s\oplus i$, where $\oplus$ denotes addition modulo two. Only $d$ supplies the required answer in every case.

A fresh binary mark $u$ changes the label $(s,i)$ to $(d,u)$ under the rule

$$
((s,i,j,w),u)\longmapsto(s\oplus i,u,j,wi).
\qquad (249.7)
$$

The word $w$ receives the previous $i$. Its last digit, together with $d$, recovers $s$. This is a bijection from the enlarged input domain onto the cases with a word one digit longer. If $w$ has length $t$, each label admits two choices of $j$ and $2^t$ words. Supplying both fresh values doubles the background per label from $2^{t+1}$ to $2^{t+2}$. We use the same identification of case counts with background as in Addendum 232.

Now retain only the triple $(s,i,j)$. Require one common update for both fresh values. The possible replacements are

$$
(s,i,j)\rightsquigarrow(s\oplus i,u,j),\qquad u\in\{0,1\}.
$$

**Theorem 249.4.** Exactly two partitions of the triples support a common reversible update. One retains $j$ alone. The other identifies all eight triples. The update is the identity in both.

**Proof.** Two successive replacements with inputs $u,v$ give

$$
(s\oplus i\oplus u,v,j).
$$

For any target $(a,b,j)$ choose $u=s\oplus i\oplus a$ and $v=b$. Thus every triple with the same $j$ is a possible two-step destination from a fixed start. All those destinations must give the same answer under $P^2$. The two values of $j$ can remain separate or be identified. Both choices work because $j$ never changes. $\square$

An independent enumeration tested all 4,140 partitions of the eight triples and found exactly these two. This conclusion concerns the specified triple and the common update. The full background, the saved word and an update conditioned on the fresh input are different comparisons.

<!-- page -->

## 249.7. What the background leaves undecided

The paired comparison in [Addendum 229](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-229-does-the-background-count-the-returns.md#L41-L75) supplies a control. The right mark records whether a pair is incomplete. Each completed pair advances the next mark. The elementary closure can be reciprocal throughout.

![A common update can cycle at constant background. Compulsory doubling can leave only a stationary distinction on the retained triple.](figures/Addenda248-249/renewals.png)

The two lowest marks follow the four-position rule in Addendum 248. On this comparison the endpoints after two returns are different and those after four agree. Theorem 249.3 therefore supplies the arithmetic sign. On the triple of §249.6 even the finest common reversible classification leaves every answer fixed.

An experiment on muscle illustrates why the boundary matters. A repeated molecular reading can be consistent with a new position of the load. An adequate account must specify what was restored at the molecular comparison, what change the mechanical comparison retained and what supplied the reference for another shortening passage. Neither the displacement alone nor the repeated molecular reading assigns the complete background change of equation (249.1).

**The enclosure determines which distinctions can return and which changes cannot be undone.** A reversible arithmetic relationship can persist through an irreversible change of the whole. Its presence follows from the distinctions the enclosure preserves across its permitted alternatives.

### Formal verification

Lean checks monotonicity on passages, the obstruction to an inverse, the renewal bijection, the three example updates, both intersection criteria, the two partitions of the triple and the implication from (249.5) with separated two-step endpoints to (249.6). The example of muscle is an interpretation. The Second Law and the choice of receiving boundary are physical inputs. The verification files include a separate enumeration of the partitions and a guide to the theorem statements.

[Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/THEOREMS.md) · [Lean sources and verification records](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/README.md) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/R2D-Addendum-249.pdf)
