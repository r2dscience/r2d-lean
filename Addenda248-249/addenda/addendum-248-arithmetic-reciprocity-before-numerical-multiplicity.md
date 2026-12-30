---
r2d_id: "addendum-248"
title: "R²D Addendum 248 — Arithmetic Reciprocity Before Numerical Multiplicity"
subtitle: "How an enclosing comparison determines a four-position arithmetic character"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 248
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

**An enclosure can determine a four-position cycle before we count how many ways there are to realize any of its positions.** Suppose two changes undo one another. The enclosure distinguishes the changes individually, yet applying either change twice gives the same result. These conditions force exactly four distinguishable effects under composition. They also determine how replacing each change by an entire passage preserves, reverses or erases the distinction between the original changes.

A block that preserves the pair gives $+1$, a block that exchanges it gives $-1$, and a block that merges the two gives $0$. The sign of a substitution made in two stages is the product of their signs. This gives the character $\chi_4$ recovered in [Addendum 247](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-247-arithmetic-reciprocity-and-the-compatibility-of-addition-and-multiplication.md) from the numbers of ways to bind one and two molecular motors. The first theorem explains why changing the number of realizations of each class leaves this arithmetic intact whenever the rule of replacement depends only on the classes.

## 248.1. The unwritten sonnet

Not every sonnet is written. An open rhyme already distinguishes possible endings. A word that completes one line can leave another incomplete. We can establish that difference even if the poet writes neither line.

[Addendum 157](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-157-what-closure-carries-across-a-boundary.md#L52-L58) used the unfinished sonnet to distinguish a constraint on composition from a pattern recognized on a finished page. The same distinction matters in arithmetic. A physical history may visit only a small part of the relationship that permits it.

Let an enclosing One specify which changes can be joined and which consequences must agree. A **replacement** here is a change that can be compared again at that same boundary. The unchanged effect is $E$. Two passages count together whenever they give the same answer in every permitted surrounding comparison.

**Area before radius** places this specification first. The numerical multiplicity of a class counts how many realizations the enclosure admits together. The present argument uses the rule for belonging to a class without assigning any such cardinality. A class can have a single realization or many. As long as the comparisons stay the same, so does the arithmetic.

<!-- page -->

## 248.2. Varying the number of realizations

Consider a rhyme scheme with a fixed order of required sounds. Suppose we give the poet many more words for one sound. If every word with that sound works in exactly the same places, we have enlarged the vocabulary while preserving the rule. We can make this statement precise for a sequence of replacements.

Let $X$ be the classes recognized by the enclosure. Write $x\to y$ for a permitted replacement. Every class has a successor. Let $\pi:Z\to X$ assign each possible realization to its class, with at least one possibility per class. We need no history of occupied classes.

The number of alternatives can vary freely under the following condition. For every pair of realizations $u,v$,

$$
\boxed{u\rightsquigarrow v\quad\Longleftrightarrow\quad
\pi(u)\to\pi(v).}
\qquad (248.1)
$$

Thus every allowed class change permits every choice of its two representatives.

**Theorem 248.1.** Suppose a reading $r$ of the realizations changes by the same reversible operation $P$ on every permitted step. There is a unique reading $q$ of the classes with $r(u)=q(\pi(u))$. The operation on $q$ is the same $P$. Conversely every such reading of the classes gives one on the realizations.

**Proof.** If $\pi(u)=\pi(u')$, choose any permitted successor class and any realization $v$ of it. By (248.1) both $u$ and $u'$ can be followed by $v$. Therefore

$$
P(r(u))=r(v)=P(r(u')).
$$

Undo $P$. The two initial readings agree. This defines $q$ uniquely on every class. Choosing representatives on each allowed step gives $q(y)=P(q(x))$ for $x\to y$. In the other direction, $q\circ\pi$ gives the required reading directly. $\square$

**The number of realizations of each class drops out of the proof.** In particular, the existence of a four-position reading is unchanged. Even the distinction between an operation and its inverse survives exactly as it was.

The condition matters. Give a single class four representatives. Permitting every transition forces a constant reversible reading. Permitting only a cycle through the four representatives allows four different answers. The counts are identical. The permitted replacements have changed.

<!-- page -->


## 248.3. Joining and substituting passages

Choose one repeatable replacement. Denote it by a mark $r$. A string of marks describes a possible passage. The empty string describes doing nothing. A comparison may report that a proposed passage is inadmissible. Such an answer must be preserved too.

Let $A$ give the answer to a complete test. It can collect all the answers required at the boundary. Following [Addendum 186, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-186-enclosing-compatibility-before-compositional-design.md#L77-L101), put

$$
U\sim V\quad\Longleftrightarrow\quad
A(BUC)=A(BVC)\quad\text{for every }B,C.
\qquad (248.2)
$$

The strings $B,C$ provide the beginning and ending of the comparison. Equality at the present cut alone can lose a difference that the ending would reveal.

Write $UV$ for joining two passages. Write $U[V]$ for replacing each mark in $U$ by a copy of $V$. For example, when $U=rr$ and $V=rrr$,

$$
UV=rrrrr,\qquad
U[V]=(rrr)(rrr)=(rr)(rr)(rr)=V[U].
$$

Parentheses show grouping. They leave no additional mark in the passage.

**Theorem 248.2.** Joining and uniform substitution are well defined on the classes of (248.2). Both operations are associative and commutative, and substitution distributes over joining.

**Proof.** When one part of a joined string is replaced, the other belongs to the surrounding test. Hence equivalent parts have equivalent joins. Joining strings of one letter commutes. This follows by moving a single identical mark from the front to the back, then repeating for the rest.

Substituting into $UV$ gives $U[W]V[W]$. Substituting $VW$ into $U$ gives $U[V]U[W]$ by commuting the intervening blocks. Induction on $U$, adjoining one mark at a time, now gives $U[V]=V[U]$. Replacing the inner passage by an equivalent one preserves the joined copies. Commutativity gives the same conclusion for the outer passage. Finally, expanding nested blocks gives $(U[V])[W]=U[V[W]]$. $\square$

Now assign lengths to the strings. Joining reads as $|U|+|V|$ and substitution as $|U|\,|V|$. A length counts formal positions in a passage. It need not count a single physical occurrence. These lengths belong to the strings. Equivalent strings can have different lengths. The use of one common mark is essential. With distinct letters, exchanging blocks can change their order.

<!-- page -->

## 248.4. The four consequences of compensation

At a fixed comparison let composition of the selected replacement classes be associative, with identity $E$. Write equality for equivalence of their effects. Allow two replacements $R$ and $L$ satisfying

$$
\boxed{RL=LR=E,\qquad R\ne L,\qquad RR=LL.}
\qquad (248.3)
$$

The first condition says the changes compensate one another. The second requires some enclosing test to distinguish them. The third says that no allowed test distinguishes their doubles. The rest of the enclosure can contain other changes, including changes that do not commute.

**Theorem 248.3.** Conditions (248.3) hold precisely when $R$ has order four and $L$ is its inverse. The two changes generate exactly the distinct effects $E,R,H,L$, with $H=RR$.

**Proof.** Substitution of $LL$ for the second $RR$ gives

$$
RRRR=RRLL=E,\qquad RRR=RLL=L.
$$

If $RR=E$, its inverse is $R$ itself, contradicting $R\ne L$. Thus $RR$ differs from $E$. Neither single can be $E$ or $H$, since cancellation would again identify the singles. These four effects exhaust all compositions, as the table shows.

| First effect | Join $E$ | Join $R$ | Join $H$ | Join $L$ |
|:---:|:---:|:---:|:---:|:---:|
| $E$ | $E$ | $R$ | $H$ | $L$ |
| $R$ | $R$ | $H$ | $L$ | $E$ |
| $H$ | $H$ | $L$ | $E$ | $R$ |
| $L$ | $L$ | $E$ | $R$ | $H$ |

Conversely, if $R^4=E$ and $R^2\ne E$, take $L=R^3$. Then $RL=LR=E$, $L^2=R^2$ and $R\ne L$. $\square$

The equivalence is important. The three conditions are an exact way of testing for order four in the language of permitted replacements. The third is a genuine restriction on the enclosure. For instance, on a cycle of three positions, advancing once and retreating once are distinct inverses. Their doubles are also distinct. The four-position conclusion would fail there.

<!-- page -->

## 248.5. The sign of a change of scale

Replace each $R$ by a block of $a$ copies of $R$. The induced map on the four effects is $D_a(X)=X^a$. Its action on the original pair gives a sign.

![The effects of replacing each mark by a block. Two substitutions preserve distinct images of R and L. Two merge them.](figures/Addenda248-249/substitution.png)

**Theorem 248.4.** Let $F(a)$ equal $+1$ if the pair is preserved, $-1$ if it is exchanged and $0$ if its two images agree. Then

$$
\boxed{F(ab)=F(a)F(b),\qquad F(a)=\chi_4(a).}
\qquad (248.4)
$$

**Proof.** Substitution of one block into another gives $D_aD_b=D_{ab}$. Once the two images agree, no common change can separate them. If both maps keep the pair distinct, their exchanges compose by the ordinary sign rule. These cases give the product law, including both zero cases.

In the order $E,R,H,L$ the signs are $0,+1,0,-1$. Repeating the block changes no answer beyond its residue modulo four. This is precisely the Dirichlet character $\chi_4$. Interchanging the names $R,L$ and taking the opposite generator gives the same sign. $\square$

In Addendum 247, equation (247.3) assumed complete multiplicativity for an arbitrary candidate reading. For this particular reading we have **derived complete multiplicativity**. The sign describes how one replacement acts on the distinction between two others.

### Why both zeros are needed

A block with effect $E$ and a block with effect $H$ both give zero. Append one $R$. The first now has effect $R$, the second $L$. The two consecutive answers distinguish every position. The four positions therefore remain necessary even though the sign has only three possible values.

The paired returns of [Addendum 229](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-229-does-the-background-count-the-returns.md#L41-L75) give another way to see it. The next mark after the lowest one reads $b(n)=\lfloor n/2\rfloor\bmod 2$. Its successive changes $b(n+1)-b(n)$ are $0,+1,0,-1$, repeating. Each change reads the same sign $F(n)$.

<!-- page -->

## 248.6. The count in muscle and the action on $i$

In my [*Langmuir* paper (2022), p. 15909](https://doi.org/10.1021/acs.langmuir.2c01622), the classification reports the number of bound motors. When the enclosure admits every labeled choice of $k$ motors from $n$, its multiplicity is $W_n(k)=\binom nk$. Neither an occupied sequence nor a contraction is required to count the alternatives.

**Proposition 248.5.** The pair of multiplicities in Addendum 247 gives the same sign as the substitution in Theorem 248.4.

$$
\boxed{
\big(W_n(1)\bmod 2\big)(-1)^{W_n(2)}
=F(n)=\sin(\pi n/2).
}
\qquad (248.5)
$$

**Proof.** Each additional available motor introduces one new pair with each earlier motor. Thus the two counts are $n$ and $n(n-1)/2$. At $n=2k$ or $2k+1$ the latter has the parity of $k$. The first count eliminates the even positions. At successive odd positions the sign alternates, beginning positive. These are exactly the values of (248.4) and of the sine at integer quarter turns. $\square$

With three motors, three singles and three pairs give $-1$. With five motors, five singles and ten pairs give $+1$. The same signs tell us that a block of three exchanges the inverse changes and a block of five preserves them.

The same formula has two different inputs. In the motor ensemble, $n$ counts available positions. In the substitution, $n$ gives a formal block length. Equation (248.5) matches the two functions at equal arguments. It makes no claim that changing the number of motors performs a cycle of molecular replacements.

### Arithmetic reciprocity

Assign the harmonic values $1,i,-1,-i$ to $E,R,H,L$. Joining effects multiplies these values. For every odd $a$, the map $D_a$ sends $i$ to $i^a=F(a)i$. At an odd prime $p$, the classical [cyclotomic Frobenius formula](https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2) identifies that power map on the fourth roots of unity with arithmetic Frobenius. Hence

$$
\boxed{\operatorname{Frob}_p(i)=F(p)i=\chi_4(p)i.}
\qquad (248.6)
$$

At two the images merge. The zero at two belongs to the extension of the arithmetic character to nonunits. Equation (248.6) is restricted to unramified primes.

<!-- page -->

## 248.7. The period belongs to the comparison

There need be no four-position relation. Even when a change can continue indefinitely, an enclosing comparison can identify all its positive repetitions. We can locate the precise source of a finite cycle.

Let $C_n$ be the class of the passage of $n$ marks in (248.2). Suppose there are only finitely many such classes. Require that appending a mark preserve every distinction,

$$
C_{j+1}=C_{k+1}\quad\Longrightarrow\quad C_j=C_k.
\qquad (248.7)
$$

**Theorem 248.6.** There is a least positive return $M$ to the empty class. Two passages agree precisely when their lengths agree modulo $M$. The following conditions are equivalent.

1. A single replacement differs from its inverse.
2. The least period exceeds two.
3. Some prime $p$ coprime to $M$ changes the generator under substitution.

**Proof.** Finiteness gives $C_j=C_k$ for some $j<k$. Cancel $j$ common final marks by (248.7). This gives a positive return. Remove complete blocks of the least return length $M$ from either passage. An equality of different remainders would give a smaller positive return by cancellation.

The inverse of $C_1$ is $C_{M-1}$. They agree precisely for $M=1$ or $2$. At either period every invertible residue fixes the generator. For $M>2$, take a prime divisor of $M-1$. It is coprime to $M$ and lies strictly between one and $M$, so it moves the generator. $\square$

For $\zeta_M=e^{2\pi i/M}$, the faithful harmonic $h(C_j)=\zeta_M^j$ satisfies

$$
h(C_{pj})=\operatorname{Frob}_p\big(h(C_j)\big),\qquad p\nmid M.
\qquad (248.8)
$$

For example, at period six the prime five sends the generator to its inverse. At period eight the prime three moves the generator to a different position from its inverse. Moving and reversing coincide at period four for the only nonidentity invertible residue.

Here the comparison determines $M$. No step sets it equal to the number of subordinate realizations. Nontriviality in Theorem 248.6 concerns the power action on the cyclic family. Whether a larger system admits that action as a change of its own complete structure requires a further comparison.

<!-- page -->

## 248.8. What the larger enclosure can preserve

Give two binary marks the possible settings $00,01,10,11$. Suppose a replacement flips any specified subset of the marks. Applying the same replacement again restores every setting. No change differs from its inverse.

Now let a replacement flip the right mark and flip the left one exactly when the right mark was set. The allowed replacement gives

$$
00\longrightarrow01\longrightarrow10\longrightarrow11\longrightarrow00.
$$

The two comparisons admit exactly the same settings. Only the second rule supplies (248.3). This is the difference between independent exchanges and the recursive pairing in [Addendum 229, §2](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-229-does-the-background-count-the-returns.md#L41-L75).

### Extension of a harmonic

A further change can also prevent a local harmonic from extending to an entire group of replacements. Suppose a permitted $S$ satisfies $SRS^{-1}=L$. Every multiplicative scalar reading $h$ of this group obeys

$$
h(L)=h(S)h(R)h(S)^{-1}=h(R).
$$

It cannot assign $i$ to $R$ and $-i$ to $L$. The cyclic calculation itself remains valid.

More generally, for a finite group $G$, form its abelianization by imposing $xy=yx$ for all $x,y$ and retaining every consequence of those identifications. Every scalar character factors through this quotient. Some scalar character distinguishes $R$ from $L$ exactly when their images in this quotient differ. Indeed, if the images differ, their quotient generates a nontrivial cyclic subgroup. A faithful character of that subgroup extends to the finite abelian group by [Conrad, Theorem 3.3](https://kconrad.math.uconn.edu/blurbs/grouptheory/charthyshort.pdf#page=6). Such a character sends $R$ to $i$ or $-i$. Inverting it if necessary gives the desired extension.

## 248.9. The organizing result

**The enclosure determines whether the distinction survives. The arithmetic character tells us how a change of scale acts on it.** This is a cyclotomic case of finite-order rank-one reciprocity over the rationals. It leaves open the general Langlands correspondence and the separate physical identification of a replacement.

[Addendum 249](addendum-249-irreversible-enclosure-and-reversible-arithmetic.md) starts with every permitted transition and tests for the four-position reading without assuming a preferred cycle.

**Verification.** Lean checks the independence result (248.1), passage algebra, compensation criterion, sign, integer selection formula, exact fourth-root calculations, period and prime tests, and conjugation obstruction. The trigonometric interpretation, cyclotomic identification and general extension theorem use the classical mathematics indicated above. See the accompanying proof guide.

[Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/THEOREMS.md) · [Lean sources and verification records](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/README.md) · [Standalone PDF](https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/R2D-Addendum-248.pdf)
