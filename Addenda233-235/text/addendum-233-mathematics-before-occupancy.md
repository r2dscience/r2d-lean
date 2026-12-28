---
r2d_id: "addendum-233"
title: "R²D Addendum 233 — Mathematics Before Occupancy"
subtitle: "The Organizing Priority of Enclosing Compatibility"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 233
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

**R²D proposes that the physical world occupies a counting framework.** Before the first occurrence, there is already a mathematical difference between a place that can be occupied in three ways and a place that can be occupied in only one. Once both are occupied, the record may read one at each. R²D assigns organizing priority to the enclosing relation that makes the three alternatives count as one place. We give an exact test for recovering such a relation from its occupied expressions and an example in which even the direction of a multiplicity difference is lost. We then identify the comparison that restores it.

### Four occupied places

Arrange four places in a ring. At each place one mark has been occupied once. The filled circles show the entire occupied record. The open circles show additional possibilities admitted by two different enclosures.

![At each of four places the same mark is occupied. A admits three, one, three and one possibilities. B admits one, three, one and three.](figures/addenda-233-235/occupancy.png)

Moving from place 0 to place 1, the available count falls from three to one in A. In B it rises from one to three. A tally of occupied marks gives the same answer at every place. Even a count of all possibilities at every adjacent pair gives four in both cases.

**The two arrangements disagree about what could replace the occupied mark.** That disagreement has a definite mathematical answer in each arrangement if we remove the record of occupation and keep all eight possibilities.

Addendum 234 turns this distinction into a test of a proposed physical state. Addendum 235 calculates its consequence for a recurrent count.

## 233.1. The One gives the ones their identity

When we count four occupied places, we have already decided what counts as a place, which marks can occupy it and which changes of mark leave it the same place. The word *one* carries that decision into the answer.

At a boundary $B_n$, let $\Omega_n$ be the admissible joint realizations and let $\pi_n:\Omega_n\to I_n$ specify which realizations count together. For a finite comparison the multiplicity of class $i$ is

$$
W_{n,i}=\left|\{x\in\Omega_n:\pi_n(x)=i\}\right| .
\qquad (233.1)
$$

[Part I, Axioms 3 and 4](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/canon/part-i.md#L4377-L4439) assign the domain and classification to the enclosing boundary. Here $\Omega_n$ denotes the formal domain $\mathfrak M_n$ of that comparison. To compute the right side we may enumerate the members in any order. Even the first member of that enumeration must qualify for inclusion. This is the sense in which R²D puts the One before the ones.

For an occupied history $H=(x_1,\ldots,x_s)$, define a second count

$$
N_i(H)=\sum_{j=1}^{s}[\pi_n(x_j)=i].
\qquad (233.2)
$$

**Proposition 233.1.** For a fixed enclosing comparison, a nonempty class has positive multiplicity even when $H$ is empty. Appending $x$ adds one to $N_{\pi_n(x)}$ and leaves every $W_{n,i}$ unchanged.

**Proof.** A member witnesses a positive fibre size. Equation (233.2) is an empty sum before the first occurrence. Appending a member adds exactly its indicator. Equation (233.1) has no history argument. $\square$

One occupied realization can recur many times. A large multiplicity can go entirely unoccupied. If an occurrence changes what can subsequently be occupied, we must write the new domain and classification. The change of boundary then becomes a further mathematical comparison.

At the next boundary, a completed occurrence can itself count as one of the alternatives in a new comparison. The identity of its subordinate source need never enter that comparison. This is recursive replacement.

### Two directions

To learn about the enclosure, we generally begin with observations. To decide what an observation counts, we begin with a comparison. [Addendum 105](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-105-the-observational-inversion.md) describes the observational inversion. The issue here is whether the first direction can always undo the second.

## 233.2. The exact limit of inference from occupancy

Let $E$ range over candidate enclosures. Let $E\Vdash o$ mean that $E$ admits the complete record $o$ available to the observer. A record may include an entire history, results of additional comparisons and the conditions under which they were made. Let $D(E)$ be the distinction we want to recover.

**Theorem 233.2.** There is one rule $f$ giving $f(o)=D(E)$ for every admitted pair $(E,o)$ if and only if

$$
E\Vdash o,\quad E'\Vdash o
\quad\Longrightarrow\quad D(E)=D(E').
\qquad (233.3)
$$

Only records admitted by at least one candidate need an answer.

**Proof.** A rule on $o$ gives one value, so all enclosures admitting it must agree. Conversely, on each admitted record take the value of $D$ in any enclosure admitting it. Equation (233.3) makes the answer independent of the choice. $\square$

The same reasoning works for partial knowledge. If the admitted candidates give the values $\{-1,0,+1\}$ for a sign, that set is the strongest unconditional answer for the record. A single sign becomes readable when the set reduces to one value.

The quantifiers matter. Each candidate can allow many histories. To defeat a proposed universal inference, a single shared history with different answers suffices. To establish that inference, every overlap must pass. The theorem does not require recovery of the entire enclosure. Two candidates can agree on the distinction of interest while disagreeing on everything else.

### A consequence for science

Suppose the target is the sign of $W_1-W_0$. In the opening example, call the common mark 0 and the two optional marks 1 and 2. An occupied history consisting only of mark 0 is admitted in both enclosures for **any finite sequence of visits**. A gives a negative sign and B a positive one. Neither more visits of this kind nor any calculation on their record can decide the sign.

A protocol that tests an unused alternative can change this conclusion. If $o'$ includes $o$ and a new comparison, some candidates previously sharing $o$ may now be separated. This is the mathematical reason to design a new measurement.

[Addendum 185, Theorem 185.5](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md#L250-L262) tests readability within a boundary. Here the candidates that share a record can themselves be different boundaries.

## 233.3. Counting the other possibility

Grant the observer every adjacent total, including the pair across the end of the list. Write the four unknown multiplicities as $a,b,c,d$. The observations give

$$
a+b=b+c=c+d=d+a=4.
$$

Subtracting consecutive equations gives $a=c$ and $b=d$. The entire set of nonnegative integer solutions is

$$
(a,b,c,d)=(t,4-t,t,4-t),\qquad 0\le t\le4 .
\qquad (233.4)
$$

Requiring one actual occupation at each site leaves $t=1,2,3$. The observations permit a rise, no change and a fall. In particular they do not supply even the direction of the comparison. Each individual place can nevertheless be distinguished from every other by some adjacent pair.

![An adjacent pair gives four in both enclosures. The first three places give seven and five. The total is eight in both.](figures/addenda-233-235/reread.png)

**Proposition 233.3.** One additional comparison, the number $T$ of possibilities at places 0, 1 and 2 together, recovers all four multiplicities in this family.

**Proof.** The new answer is $T=a+b+c=4+t$, so $t=T-4$. Equivalently the missing place has $8-T$ possibilities. Substitution in (233.4) gives the others. $\square$

This is a comparison of possibilities. Counting the three occupied marks would give three in both cases. The experiment must have access to the alternatives whose number is at issue.

For A the logarithmic ratio $\ln(W_1/W_0)$ is $-\ln 3$. For B it is $+\ln 3$. To infer a physical displacement from either sign would additionally require a relation between this multiplicity, the applied constraints and the movement being measured. We have established the sign of a count comparison before assigning it a physical role.

## 233.4. A defined One without a preferred one

Two marks can agree or differ. Permit a simultaneous reversal of their colors. What remains defined is the relationship

$$
D(a,b)=a\oplus b ,
$$

where $\oplus$ denotes addition modulo two. Call agreement **Zero** and disagreement **One** in this comparison.

![Both 00 and 11 give Zero. Both 01 and 10 give One.](figures/addenda-233-235/marks.png)

**Proposition 233.4.** A reading of two binary marks survives simultaneous reversal exactly when it is a function of $D$. Neither individual color is such a function.

**Proof.** Use a simultaneous reversal if needed to put the first mark at zero. The second then equals $D$. Thus the invariant reading has value $f(0,D)$. Conversely reversal leaves $D$ unchanged. The assignments $00$ and $11$ agree on $D$ and differ at both marks. $\square$

A Zero has two compatible realizations here. So does a One. We must distinguish the **value** of a comparison from the **multiplicity** of the class that realizes it. Both multiplicities in (233.1) are two. The names 0 and 1 remain ordinary integers wherever we use them as numbers.

### When a convention is insufficient

Put three binary marks around a triangle. Specify the three edge differences $i,j,k$. A single assignment to the vertices exists exactly when $i\oplus j\oplus k=0$. Each vertex enters twice. Conversely assign the vertices $0,i,i\oplus j$ and check the last edge.

The specifications $100$ and $010$ each fail. Their sum $110$ succeeds. More generally two specifications add to a realizable one precisely when their failures have the same parity. A rule can therefore give a well-defined whole even when neither proposed part admits consistent labels. This is a stronger failure than lack of a preferred color.

## 233.5. The distinction that survives replacement

The arithmetic comparison that motivated this investigation concerns a class and its possible labels. In the notation of [OpenAI’s Synthetic Arithmetic Cohomology I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L36415-L36462), one passes from labels to classes modulo labels already available in the background. Write the associated exact sequence as

$$
0\longrightarrow\mathcal Q_M\longrightarrow\mathcal L_D(M)
\longrightarrow W_D(M)\longrightarrow0.
$$

On a fixed test $U$, the [connecting homomorphism](https://stacks.math.columbia.edu/tag/01FT) sends a class $s$ to an obstruction $\delta(s)$ in $H^1(U,\mathcal Q_M)$. Exactness says that a label on all of $U$ exists precisely when $\delta(s)=0$. If $s=u+v$ lifts and the coefficients are binary, then $\delta(u)=\delta(v)$. Either both lift or neither does. The triangle exhibits this cancellation in a finite calculation. With an actual decomposition as in [Part II](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L4491-L4566), the additional work is to identify the two components and evaluate the obstruction on the specified test. The sheaf $W_D(M)$ and the integer $W_{n,i}$ serve different purposes.

An undefined subordinate label can therefore mean two different things. The comparison may leave several choices equivalent, or there may be no consistent choice on the whole test. Neither conclusion calls the integers themselves into question.

### A comparison defined entirely within R²D

Fix a nonempty finite class $\Omega$ of size $N$. For a proposed binary reading $f$ of its members, record only

$$
D_f(x,y)=f(x)\oplus f(y),\qquad x,y\in\Omega .
$$

**Theorem 233.5.** The record vanishes exactly when $f$ is constant. Two readings give the same record exactly when one equals the other everywhere or reverses it everywhere. If $f$ and $g$ differ at $k$ entries, the fewest changes needed to realize $D_g$ starting from $f$ is $\min(k,N-k)$.

**Proof.** Equality of records makes $f(x)\oplus g(x)$ independent of $x$, by comparing with any fixed member. The two possible constants give the two representatives. They require the complementary counts of changes. $\square$

If a sequence changes the answer at each member once, one member at a time, the final record equals the first. At every intermediate step one can compare an altered answer with an unaltered one. Their relationship has reversed. This gives a first return after $N$ changes, under the stated rule. The comparison alone prescribes neither the visiting order nor a speed.

## 233.6. One replacement and one repeated occurrence

Suppose an enclosure requires an answer to each permitted ending. A beginning $h$ then determines an entire row $P_h=(P(h,t))_t$. Two beginnings can replace one another for this purpose when their rows agree.

If each later test $t$ after a passage $a$ was already covered by the earlier test $at$, equal rows stay equal. Indeed $P(ha,t)=P(h,at)$. Include unavailability as an answer whenever it matters. Iteration gives nested classes of interchangeable beginnings. This is the condition under which a permission, once gained, persists.

**Proposition 233.6.** Count one change when one unordered pair of beginnings gains or loses permission to substitute. If the final number of permitted pairs exceeds the initial number by $G\ge0$ and $R$ permissions were lost along the way, the cost is $G+2R$.

**Proof.** The number of gains is $G+R$. Count gains and losses together. Nested replacement attains the lower bound $G$. $\square$

This is a shortest change in a specified count. It does not select a unique sequence of intermediate classes. It prices neither mechanical work nor elapsed time.

### Two exact tallies for a binary replacement

Begin with unit classes. Join disjoint pairs recursively, keeping the resulting class as one possible input to the next comparison. A complete binary tree with $W$ starting alternatives contains $W-1$ joins. The two child counts add, and a final join adds one to their combined tally.

If every path from a starting alternative to the whole must contain the same number $d$ of joins, both child trees have common depth $d-1$. Induction gives

$$
W=2^d,\qquad \text{total joins}=2^d-1.
\qquad (233.5)
$$

Joining two alternatives and then a third gives three possibilities, two joins and paths of lengths one and two. Recursive replacement permits this tree. A common depth is an additional requirement. At common binary depth, one further level doubles multiplicity. A further occurrence of the same class adds one to its history. The enclosing comparison specifies which tally a later answer needs.

## 233.7. The choice of unit can reverse a result

Fill six places with three returns $Q$ and three complements $C$. The comparison asks whether the last two entries differ. There are $\binom63=20$ complete assignments. For unlike endings the first four places contain two of each kind and the remaining two have two orders. The answer is yes in $2\binom42=12$ cases.

Now let each permitted choice between two next letters receive equal weight. When only one letter remains possible, give it the whole remaining weight. Five binary marks suffice. Leave an unused mark free to take either value. There are 32 equally counted inputs.

![The final two entries differ for 12 of 20 complete assignments but for 12 of 32 equal binary inputs.](figures/addenda-233-235/majority.png)

For an unlike ending the first four choices are free and balanced. The fifth chooses the order of the remaining letters. Each of these twelve words receives precisely one input. A word such as $QQQCCC$ receives four, since the final two binary marks have no further work to do.

**Proposition 233.7.** The two ways of counting admit exactly the same words. They give opposite majorities. To make every answer the same at least cost, we would change the eight agreements under the first count and the twelve disagreements under the second.

**Proof.** Every admissible word can be followed by choosing its next letter whenever a choice is available. Forced continuations preserve the required counts. The respective shares are $12/20$ and $12/32$. $\square$

This also explains why knowledge of every attainable final expression can fall short. We have identified all twenty expressions. We still have to say which alternatives count equally. The [carried multiplicity of Addendum 213](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-213-the-form-of-muscle.md#L63-L107) supplies the first rule when every completion counts once. Equal local choices supply a different rule.

## 233.8. The direction of organizing causality

In R²D, **we have been counting backwards** when we let the identities of the occupied ones explain the very comparison under which they acquire those identities. The four-place example gives that sentence a mathematical test. An account starting with the same four occupied marks can require opposite answers about the enclosing possibilities. Even perfect accuracy in reading those marks leaves the opposition intact.

There is a precise sense in which one description comes before another. On a common domain write $F\succeq G$ if equality of $F$ always entails equality of $G$. This relation composes. It is strict in the direction from $F$ to $G$ precisely when some two cases agree on $G$ and differ on $F$. In §233.3 the full table determines all the adjacent totals. The totals leave three possible tables even after we supply the occupied marks. The sign of the difference survives in only one direction.

No clock enters this argument. *Before* expresses a dependence of definitions. It places no mathematical event at an earlier instant than the first physical event.

The enclosure alone may also admit many different occupied histories. Organizing priority concerns **what qualifies as an occurrence**. The selection of a particular occurrence is a further question. Confusing these two claims would make the same mistake in the other direction.

### From mathematics to the physical world

[Addendum 184](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-184-area-before-radius-in-mathematics-and-physics.md) places the organizing comparison before its mathematical and physical readings. [Addendum 201](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-201-geometry-matter-and-motion.md) develops geometry, occupancy and permissible changes within one landscape. Here we can state exactly how far the priority argument goes.

A physical realization of a specified comparison must preserve every distinction that can change a required answer. Any proposed physical framework that identifies two such cases fails on the ending that separates them. Different physical frameworks can obey this condition. They can agree on all the required distinctions and differ in their further structure.

Thus **mathematics can exclude a proposed physical account before it identifies the physical account that succeeds**. Experiment tells us which comparisons nature sustains. The next addendum begins with one such measurement.

### Formal verification

The Lean companion checks the overlap criterion, both four-place results, the binary and triangle comparisons, the least label cost, nested substitution, the count identities and the six-place reversal. The binary obstruction calculation assumes additivity and the lift criterion. The sheaf construction is cited separately. The physical interpretation of priority is the R²D thesis.
