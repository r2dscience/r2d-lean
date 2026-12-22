---
r2d_id: "addendum-185"
title: "R²D Addendum 185 — Recursive Replacement, Finite Resolving Power, and the Two Readability Horizons"
subtitle: "What an enclosing comparison must preserve"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 185
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-22"
revision_date: "2026-12-22"
canon_revision: "2026-09-25"
approval_date: "2026-12-22"
promotion_basis: "explicit_author_authorization_2026-12-22"
---

**Josh E. Baker** · December 22, 2026  
**Status** Author-approved for canon publication

**I can count twelve closures without knowing which plates made any one of them. I cannot count twelve closures if the eleventh and the twelfth leave me with exactly the same record.**

In Addendum 184 I let a latch close whenever eight pins entered eight corresponding holes. With one choice of plates I counted 1,280 pairs that fit. These were 1,280 ways of making **One** connection. Each time I made the connection, I advanced a strip of paper by *one* equal step.

I now draw a line across the strip twelve steps from the start. I want the feed to stop the first time the line reaches a pointer.

A ruler or a clock has to solve this same problem. Recursive replacement alone places no common finite limit on how far I can count. A fixed finite enclosing multiplicity does. The limit works in two directions. At the quantum horizon we lose access to the subordinate distinction. At the gravitational horizon we lose access to the enclosing recurrence.

## 185.1 The twelfth closure

Only the last step needs to ring a bell. The bell can be silent at both the fifth and the seventh step. The complete arrangement that determines when it rings has to distinguish those positions.

Suppose the fifth and seventh closures left the same complete record. Give each five more closures. If the same record followed by the same step always gives the same next record, the records still agree. One count has reached twelve. The other has reached ten. The bell must ring for one and remain silent for the other.

The same argument applies to any two positions up to the finish. From the later one, count the steps still required to finish. Apply that many steps to both. Only the later one finishes.

The twelve-step comparison therefore requires thirteen distinguishable positions, including the start. The strip itself can supply them. A counter can also supply them. If a separate mechanism trips the bell, its relation to the strip belongs in the comparison.

**Recursive replacement allows the identity of each pair of plates to disappear. The enclosing interval determines which differences between the accumulated counts have to survive.**

## 185.2 What counts as the same position

I can use the same mark on a wheel for the first turn and the twelfth. The mark identifies a position within a turn. To make it a measure of twelve turns I need a relationship that distinguishes how many turns have been completed.

Addendum 171 gives an exact example of what the enclosing relationship contributes. I followed four cycles of five positions each. In that example I reversed one of five marks at a time. A cut labels a place in the original passage of fifteen changes. The table gives the order in which each cycle visits its cuts.

| Cycle | Successive cuts before returning to the first |
|:------|:---------------------------------------------|
| I | 0, 1, 2, 13, 14 |
| II | 0, 3, 6, 9, 12 |
| III | 1, 2, 3, 4, 5 |
| IV | 7, 8, 9, 10, 11 |

In cycles I and III I pass from cut 1 to cut 2. In both I have just reversed the mark called C. Even knowing the two cuts and the net reversal leaves the next cut unresolved. In cycle I it is 13. In cycle III it is 3.

I checked every position in Lean.

| What I retain | Distinct readings |
|:--------------|:-----------------:|
| The present cut | 15 |
| The present cut and the next cut | 19 |
| The present cut and the next two cuts | 20 |

Once I can distinguish the twenty positions, I can follow any number of further cuts in these cycles. I still have no count of how many times I have gone around a cycle.

The extra cuts come from further comparisons. No calculation on cut 2 alone can tell me which cycle I am following. At the latch a further comparison can likewise distinguish how far the strip has advanced while leaving the identity of every pair of plates unresolved.

Sometimes I need to count the ways of continuing. Two positions can admit the same next cuts and admit different numbers of ways of reaching them. In that case the counts distinguish the positions.

For a fixed set of permitted comparisons, I group positions that give the same reading. For each permitted comparison, I then count the ways each position can continue into each group. I separate positions whenever the counts differ and repeat the comparison with the finer groups.

**If one complete round leaves every group intact, all further rounds will do so.** The next round has exactly the same groups and the same permitted comparisons to work with. A failure to separate two positions with one selected test leaves the other permitted tests open.

## 185.3 One finite multiplicity across comparisons

At a fixed finite boundary $B$, let $\pi_B$ classify the compatible realizations. The number $K_B$ of readable classes that can actually occur is

$$
K_B=|\mathrm{im}\,\pi_B|=|\{i:W_{B,i}>0\}|\leq\Theta_B.
\qquad (185.1)
$$

The number of ways to be in a class and the number of classes I can distinguish enter this equation separately. A million pairs of plates can all give the same reading at the latch. Here $W_{B,i}$ counts the realizations of class $i$ and $\Theta_B$ counts all compatible realizations at the boundary.

I now consider the classes distinguished by successive comparisons. I retain all earlier readings, so each new class belongs to one earlier class. Every earlier class still has at least one realization. At each stage there are finitely many classes. Call the map from a finer class to its earlier class $p_n$.

**Theorem 185.1.** The comparisons eventually stop separating classes if and only if we can assign positive integer counts to all classes and recover every earlier count by addition.

$$
w_n(i)=\sum_{j:\,p_n(j)=i}w_{n+1}(j).
\qquad (185.2)
$$

In (185.2) the sum runs over all finer classes contained in $i$. Summing over $i$ gives the same finite total $T$ at every stage. Each class requires at least one unit. Each round that separates a class adds at least one class. Starting with $m$ classes, at most $T-m$ rounds can introduce a new distinction.

Conversely, once splitting stops, count each remaining class once. Assign to each earlier class the number of those final classes it contains. The counts satisfy (185.2).

On one fixed finite domain I can count the original realizations in each class. Equation (185.2) follows immediately. Even if the same class is realized again and again, the number of distinct classes can never exceed that original total. A change of boundary requires more care. The new boundary defines its own compatible realizations. Its native multiplicities need not be the weights in (185.2).

Suppose every old class admits two new classes. Count each new class once. Every earlier count doubles on regrouping. Every earlier ratio survives. I can repeat this construction indefinitely. To support ten such divisions of a single class with a common integer count, I need at least 1,024 units at the start. To support eleven I need at least 2,048.

**Preserving all the ratios leaves open how many further distinctions the enclosing comparison can support.**

## 185.4 Every wheel completes a turn

I mark one of twelve equally spaced positions on a wheel. A fixed pointer reads marked or unmarked as I advance one position at a time. At the start I can distinguish two classes of positions.

If I know the wheel has twelve positions, the first eleven readings, including the starting reading, determine the starting position. If all eleven are unmarked, the mark must be in the one remaining position. Ten unmarked readings still leave two possibilities.

Now let the wheel have any finite number of positions. I know it has one mark. I have yet to learn its period.

The first sighting tells me how far I was from the mark. The second tells me the period. With those two readings I can predict the entire remaining pattern. I can allow two interchangeable ways of realizing each advance. Neither sighting has to distinguish them.

Each wheel’s period and starting position can be identified in finitely many advances. For any proposed limit, two positions on a sufficiently large wheel can agree throughout the observation and differ on the very next advance.

**Every finite succession of unmarked positions occurs on some wheel. No wheel in the collection remains unmarked forever.**

This distinction gives a second way to state the stopping condition. Assume that at each finite depth the comparisons distinguish finitely many classes.

**Theorem 185.2.** One finite classification suffices for every permitted continuation exactly when both of the following conditions hold.

1. For each position, after some finite number of complete rounds, every position still grouped with it agrees on all permitted continuations.
2. Every nested choice of compatible classes, one at each depth, contains at least one position common to them all.

If there were no common stopping depth, at least one initial class would require arbitrarily deep comparisons. At least one of its finitely many subclasses would have to do the same. Continuing the selection gives a nested sequence. The second condition supplies a position in every selected class. The first condition settles that position at finite depth. At that depth its entire class is settled, contrary to the selection.

Conversely, once the classes stop splitting, every position is settled. Any member of a selected class at that depth belongs to the entire nested sequence.

The wheels satisfy only the first condition. Allow every possible sequence of marks and blanks and the reverse holds. Every consistent sequence occurs, but any finite prefix still admits two different next readings.

## 185.5 Measuring the two sides of closure

At the latch I can distinguish an open connection from a closed one. At the feed I can distinguish how many closures have occurred since I set the strip at zero. The fit determines which pairs can close the latch. The feed carries each completed connection forward as one advance of the strip.

In Part I the same recursive realization has two readings. At one boundary I can distinguish a local closure. At the next I count an enclosing occurrence. The enclosing compatibility specifies which subordinate realizations can count as that occurrence. Reading the count from the strip follows this relationship in the opposite direction.

I hold the observing boundary $B_O$ fixed. I compare it with $B_j$. Let $|\lambda_O|$ and $|\lambda_j|$ be the magnitudes of the distinguishable intervals. Write $C_O$ and $C_j$ for the completed recurrence totals in one common comparison. I take all four counts to be positive integers.

When every adjacent recurrence ratio belongs to this common domain, the intermediate totals cancel in their product. Part I’s accumulated imbalance becomes

$$
H=\Lambda-\Gamma=\ln\frac{|\lambda_j|}{|\lambda_O|}-\ln\frac{C_j}{C_O}.
\qquad (185.3)
$$

I can make the comparison entirely in counts. Clearing the two denominators gives

$$
d=|\lambda_j|C_O,\qquad r=|\lambda_O|C_j,\qquad H=\ln(d/r).
\qquad (185.4)
$$

Multiplying both products by the same positive integer leaves their ratio unchanged. They have no units of length or time. Reversing both comparisons exchanges the products and changes the sign of $H$.

Part I gives the imbalance. To ask how much resolving power it requires, I have to specify a measurement. Take the larger product as the span $L$. Use $d$ as the step in the distinguishability trial and $r$ as the step in a separate recurrence trial. In each trial I have $K$ distinguishable positions, including the origin. I have to recognize the first completed step that reaches or passes the end of the span. Equal records must still agree after the same permitted step.

With step $s$ I need $\lceil L/s\rceil$ advances. By the twelfth-closure argument the trial fits precisely when

$$
L\leq (K-1)s.
\qquad (185.5)
$$

A counter that advances one position at a time and holds at its last position attains this bound. For a span of five and a step of two, the readings are 0, 2, 4 and 6. Stopping at 4 would answer a different question.

## 185.6 The minimum resolving power

If the steps are equal, each reaches the end in one advance. Otherwise I have to repeat the smaller step.

**Theorem 185.3.** Give each trial the same allowance $K\geq 2$. Applying (185.5) twice gives two equivalent ways to state the exact condition for both trials to fit.

$$
r\leq(K-1)d,\quad d\leq(K-1)r
\quad\Longleftrightarrow\quad |H|\leq\ln(K-1).
\qquad (185.6)
$$

The ratio of the larger count to the smaller is $e^{|H|}$. Rounding up to a completed step and including the origin gives the least allowance that suffices for both trials.

$$
K_{\min}=1+\left\lceil e^{|H|}\right\rceil.
\qquad (185.7)
$$

Take a counter with three positions. It can register zero, one advance and two advances.

| d | r | Positions needed with d | Positions needed with r | What fits |
|:--|:--|:------------------------|:------------------------|:----------|
| 1 | 3 | 4 | 2 | r alone |
| 1 | 2 | 3 | 2 | Both |
| 2 | 1 | 2 | 3 | Both |
| 3 | 1 | 2 | 4 | d alone |

A ratio of two to one is still inside the interval. At three to one the smaller step requires a fourth position. Reversing the ratio changes which comparison fails. It leaves the number of required positions unchanged.

**The magnitude of the imbalance determines the resolving power required. Its sign determines which comparison fails first.**

The bound applies to the two separate trials. It gives the number of positions a suitable counter needs. It leaves open whether a particular physical system can use all those positions in the required order.

A fixed ratio of three to one can defeat a three-position counter forever. A four-position counter can measure that same ratio forever. A stronger result holds when $H$ grows without bound in one direction. For every fixed finite allowance of at least two positions, eventually only the $d$ trial fits as $H\to+\infty$, and only the $r$ trial fits as $H\to-\infty$. Each of these statements for every fixed allowance also implies the corresponding limit.

## 185.7 What a common count guarantees

Suppose I can replace the counter each time I enlarge the comparison. At stage $n$ give it $n+2$ positions. Set $d=n+1$ and $r=1$. The imbalance grows without bound. Both trials always fit. Every counter is finite.

The limit therefore depends on what the observing boundary can retain across comparisons.

Fix the observing boundary and the comparisons it permits. Let $K_n$ count the classes it can distinguish after $n$ rounds of the complete comparison in §185.2. Assume each $K_n$ is finite and at least two. Assume I can use these positions for each trial in §185.5. I fix this family of comparisons before varying the counts presented to it.

**Theorem 185.4.** Under these conditions the following statements are equivalent.

1. After some finite round no permitted continuation distinguishes two positions still classed together.
2. The classes admit one finite total distributed in positive integer counts according to (185.2).
3. There is a single finite upper bound on all the $K_n$.
4. For every sequence of positive count pairs with $H\to+\infty$, eventually only the distinguishability trial fits.
5. For every sequence of positive count pairs with $H\to-\infty$, eventually only the recurrence trial fits.

Theorem 185.1 gives the first three statements together. A common bound on the $K_n$ bounds the right side of (185.6). Either divergence eventually exceeds that allowance in its own direction.

For the converse, every earlier class is represented at the next round. The numbers $K_n$ can only increase or stay the same. If they have no common bound, they tend to infinity. Set $d=K_n-1$ and $r=1$. Both comparisons fit at equality for every $n$. Exchanging $d$ and $r$ gives the converse in the other direction.

The words *for every sequence* matter. A particular imbalance can outrun a growing counter. The common bound is necessary for the guarantee across all divergent sequences in this model.

The counts presented for comparison can vary independently of the counter. If both counts were fixed functions of one finite record, they could take only finitely many pairs of values. Neither divergence could then occur.

**Recursive replacement permits the comparison to continue. One finite enclosing count limits how many new distinctions those comparisons can require.**

## 185.8 What the surviving relationship can tell me

I cover the second of two switches. The first is up. I can no longer see the position of the second.

If the switches share a rigid bar that keeps them parallel, I know the second is up. Remove the bar and allow all four settings. Seeing the first switch up now leaves two possibilities for the second.

I can recover the answer even with the bar removed. Before I cover the second switch I arrange for a lamp to light whenever the switches agree. The first switch is up and the lamp is dark. The second switch is down.

| Permitted settings | What remains readable | Second switch |
|:-------------------|:----------------------|:--------------|
| Both alike | First up | Up |
| All four | First up | Up or down |
| All four | First up, lamp dark | Down |

I have covered the same switch in all three experiments. In the first the enclosing compatibility supplies the answer. In the third a surviving comparison supplies it. Only in the second have I lost the distinction.

The lamp contributes a real distinction to the complete record. I have to include it when I count what the observer can read. Equation (185.7) gives the capacity for each separate trial. An instrument that also records agreement requires its own count.

Let $x$ and $y$ range over compatible realizations. Let $q$ be the complete reading that survives, including every retained reference. Let $u$ be the distinction I am trying to recover.

**Theorem 185.5.** The distinction is unreadable from the surviving record exactly when there are two compatible realizations for which

$$
q(x)=q(y)\qquad\mathrm{and}\qquad u(x)\ne u(y).
\qquad (185.8)
$$

No assignment of one answer to that reading can be correct for both realizations. Conversely, if every realization giving the same reading gives the same answer, that answer is defined on the readings that occur. The proof works in either direction of the comparison.

The direct trial can therefore fail even when the distinction remains completely recoverable. The Lean examples hold the trial capacities fixed and change only the permitted pairs or the retained reference.

**To establish a loss of readability I have to show what can still differ when everything the observing boundary can read is the same.**

## 185.9 The two readability horizons

I keep the observing boundary fixed between the two horizons. I can use a local clock to compare a subordinate recurrence even when I cannot resolve the geometry of what recurs.

**At the quantum horizon, recurrence remains readable.** In the fast subordinate direction of Part III, I can resolve a frequency in the blackbody spectrum. I can compare the occupancy at that frequency across temperatures. Resolving the frequency requires no identification of the individual returns. To establish the loss, two realizations must agree on the entire surviving record, including the spectrum, and differ in the subordinate distinction. The negative direction of $H$ describes the growing relative demand on the distinguishability comparison.

**At the gravitational horizon, distinguishability remains readable.** In the slow enclosing direction, Part III reads retained multiplicity through horizon area. Here the test requires two realizations that agree on the entire surviving record, including the area, and differ in the directed recurrence connecting that boundary to the enclosing occurrence. A local clock can continue to run. The positive direction of $H$ describes the growing relative demand on the recurrence comparison.

Between these limits a thermodynamic comparison can retain both readings. Nondirectional background can still supply a reference at either limit. Changing the observing boundary changes the comparison, as Addendum 163 explains.

The Lean proofs establish the counting conditions. Applying them to a physical horizon requires a calibrated hierarchy, an account of which comparisons the observer can make, and the loss of recovery in (185.8) while the other reading survives. The two switch settings in §185.8 demonstrate the logical test. Physical evidence has to come from the system under study.

At the latch the 1,280 compatible pairs constitute **One**. The strip replaces the identity of the particular pair by its consequence, *one* advance. It retains the difference between eleven and twelve. If I remove the strip and every other record of the count, the latch can still close. I have lost the means of identifying the twelfth closure.

**The enclosing relationship determines what counts as one, how many repetitions I can distinguish, and which side of closure I can still read. That is area before radius.**

## 185.10 Verification and sources

1. Josh E. Baker and Julie A. Ellsworth, R²D canon. [Part I, §§6.1–6.2](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html) defines the imbalance. [Part III, §§1.11–1.15, 2.20–2.22 and 10.3–10.6, 10.27](https://r2dscience.github.io/r2d-canon-publication/canon/part-iii.html) gives the physical interpretation.
2. [Addendum 163, §163.1](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.html), [170, §170.7](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-170-what-a-readability-horizon-conceals.html), [171, §171.7](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-171-what-counts-as-one-replacement.html) and [184](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-184-area-before-radius-in-mathematics-and-physics.html) give the observing boundary, paired readings, cycles and latch.
3. Josh E. Baker, R²D Formal Foundations. The [published replacement proofs](https://github.com/r2dscience/r2d-lean/tree/1a46306c1eff48e4e1b8e221d9d8ca130a8a1f5e/ReplacementClosure) support §§185.2–185.4. The [Lean companion to Addendum 185](https://github.com/r2dscience/r2d-lean/tree/main/Addendum185) includes the measurement proofs, 20 new results in `Addendum185.lean` and `Recovery185.lean`, and 12 application checks. Its [theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum185/Theorems.md) maps the proofs to this text. All were checked locally with Lean and mathlib 4.19.0.
