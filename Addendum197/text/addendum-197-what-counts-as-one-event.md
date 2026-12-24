---
r2d_id: "addendum-197"
title: "R²D Addendum 197 — What Counts as One Event?"
subtitle: "Enclosing compatibility, recursive replacement, and the origin of temporal ordering"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 197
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

**I have six readings of three events. Which two readings belong to each event? Can the relationship that makes two readings One also determine which event can come first?**

In [Addendum 195, Sections 195.1–2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html) I covered a third clock and asked which readings of the first two could replace one another. Here I uncover the reference and cover the correspondence between the readings.

## 197.1 Which two readings count as One?

Each of two counters, $P$ and $Q$, gives me a one, a two and a three. Each event has one reading at each counter. I name the events $A,B,C$ by their readings at $P$. Consider two ways the enclosing comparison can assign the readings at $Q$.

| Event | $P$ in both | $Q$ in I | $Q$ in II |
|:---:|:---:|:---:|:---:|
| $A$ | 1 | 1 | 1 |
| $B$ | 2 | 2 | 3 |
| $C$ | 3 | 3 | 2 |

In I, the two twos belong to one event. In II, they belong to two events. Neither counter considered separately can tell me which table I have.

Suppose I ask whether $B$ can come first. I will give a single rule for counting the extensions of each event against a common reference. In I, the rule admits just $ABC$ and $CBA$. In II, it admits all six strict orders. In particular, $B$ can come first and either $A$ or $C$ can follow it.

I can even arrange for every pair to come in each order equally often in both tables. What did I lose when I counted the pairs?

The question arises in [Jennifer Lorraine Nielsen’s account of temporal ordering](https://philarchive.org/archive/NIEWEG). I will first settle the counting question. Then I will give the conditions under which the orders I count are the orders of three simultaneous flashes read in different inertial frames.

## 197.2 What did I count when I counted three?

Two detectors each register a pulse. I count two detector responses. How many emissions did I count? One emission could have reached both detectors. Two different emissions could have reached one detector apiece. I have to specify the enclosing occurrence for which the responses are possible joint readings.

In [Part I, Sections 3.2, 3.3 and 3.8](https://r2dscience.github.io/r2d-canon-publication/canon/part-i.html), $W$ counts possibilities and $\nu$ counts realized instances in the specified domain. I use *event* here for one such instance at the boundary under consideration. A measurable event in [Addendum 152](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-152-states-and-processes-as-complementary-reads-of-enclosing-compatibility.html) is a set of possibilities. I can realize a possibility twice without changing its classification. The coordinate $\tau=\ln\nu$ then records a change in occurrence count. The value $\ln 2$ alone cannot tell me which instance came first.

Let $\omega$ range over the complete assignments permitted by the enclosure. Suppose each mark $a$ belongs to one occurrence $\kappa_\omega(a)$ in that assignment. For a retained reading $R(\omega)$ ask the question

$$
Q_{ab}(\omega)=[\,\kappa_\omega(a)=\kappa_\omega(b)\,].
\qquad (197.1)
$$

**Theorem 197.1.** The reading determines the grouping of the marks into occurrences exactly when, for every pair $a,b$,

$$
R(\omega)=R(\omega')\quad\Longrightarrow\quad
Q_{ab}(\omega)=Q_{ab}(\omega').
\qquad (197.2)
$$

**Proof.** Equal readings must give equal answers to every question I can answer from the reading. Conversely, choose any permitted assignment giving the observed reading. By (197.2) every other such assignment gives the same answers. They specify exactly which marks belong together. $\square$

I need no common name for an emission across alternative assignments. If a mark can combine several emissions, I must specify that incidence relation and ask the corresponding questions of it.

In Section 197.1 the one-to-one correspondence guarantees three occurrences. All $3!=6$ matchings give that answer. I can know exactly how many events occurred while being unable to identify the two marks of even one event.

## 197.3 Can the same One occur twice?

I count one complete turn of a crank each time its mark returns to the top after a full revolution. Two different ways of completing a turn can replace one another in this count. I turn the crank twice. The counter reads two.

For the receiving tests $T$ in a family $\mathcal T$, I can retain just the answers to those tests. The largest classes on which every answer survives replacement are given by

$$
x\sim y\quad\Longleftrightarrow\quad
T(x)=T(y)\quad\text{for every }T\in\mathcal T.
\qquad (197.3)
$$

Merging any two classes would identify readings separated by a test. Within each class every test has one answer. This is the replacement criterion of [Addendum 171](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-171-what-counts-as-one-replacement.html) and [Addendum 186, Sections 186.2–4](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html). Equality of kind leaves the count of realized instances open.

The question “Can one complete turn replace another?” concerns the answers carried to the receiving boundary. The question “Did both counters register the same turn?” concerns the correspondence in (197.1).

I now fix the occurrences to be compared. Let $D$ contain the complete readings permitted together by the enclosure. Each $d\in D$ retains a common reference and any correspondence needed for the comparison. Write $D_{ab}$ for the readings in which $a$ comes strictly before $b$. I allow ties.

**Proposition 197.1.** Suppose strict precedence is transitive in each reading. A proposed order $e_1,\ldots,e_n$ is admitted by one reading exactly when

$$
\bigcap_{i=1}^{n-1}D_{e_i e_{i+1}}\ne\varnothing .
\qquad (197.4)
$$

**Proof.** A reading giving the order belongs to every set in the intersection. One member of the intersection gives every successive comparison. Transitivity supplies all the remaining comparisons. $\square$

When I read $B$ before $A$ against one reference and $A$ before $C$ against another, I have yet to read $BAC$. I need a single member of $D_{BA}\cap D_{AC}$. I can now ask which counts determine that intersection.

## 197.4 What does the common reference count?

Give the event with marks $p,q$ four disjoint classes of compatible ways. The first comparison distinguishes $p$ ways from its complement in four. The second distinguishes $q$ ways from its complement in four. Keep the two comparisons labeled.

$$
x=(p,4-p,q,4-q).
\qquad (197.5)
$$

Every row has eight ways. In II, for example, $B$ has $(2,2,3,1)$. The two and the three belong to the same occurrence. Exchanging the $(q,4-q)$ entries of $B$ and $C$ takes me from II to I.

Suppose each way in class $j$ has $w_j$ distinguishable extensions in a further comparison. The class determines how many extensions each of its ways has. The same setting applies to every row. I count each extension once. Disjoint alternatives add, giving

$$
N_w(x)=\sum_{j=1}^4 w_j x_j .
\qquad (197.6)
$$

This is the sum of compatible products of Addendum 186. The enclosure specifies which alternatives are distinct and which extensions go with each. I have used no order of the events to assign those multiplicities.

Let $M$ be a positive integer and permit the integer contrasts $u,v$ for which all four multiplicities are positive.

$$
w=(M+u,M-u,M+v,M-v),\qquad |u|,|v|<M.
\qquad (197.7)
$$

The sum of the four multiplicities is always $4M$. Expanding (197.6) gives

$$
N_w(x)=8M+2L_{u,v}(p,q),\qquad
L_{u,v}(p,q)=u(p-2)+v(q-2).
\qquad (197.8)
$$

I put the smaller count first and require all three counts to differ for a strict order. I can subtract the common $8M$ and divide by two without changing a single comparison. At $u=v=0$ all three events have the same count. The tie leaves all three occurrences distinguishable by their marks.

I have ordered extension counts. I will specify in Section 197.12 what else is required to read such an order against a clock.


## 197.5 Can the middle event come first?

I now vary the setting while keeping the matching fixed. I write the three values of $L$ in the fixed label order $A,B,C$. From (197.8) I obtain

$$
\begin{aligned}
\mathrm{I}\quad &(-u-v,\ 0,\ u+v),\\
\mathrm{II}\quad &(-u-v,\ v,\ u).
\end{aligned}
\qquad (197.9)
$$

**Theorem 197.2.** Give each list the marks $1,2,3$ exactly once. For every integer $M\geq 2$, the number of strict orders admitted by (197.7) is two if the middle marks belong to the same event and six if they belong to different events. The least baseline permitting any strict order is $M=2$.

**Proof.** In I, the comparison of $B$ with $A$ and the comparison of $C$ with $B$ have the same difference. Thus $B$ is strictly between the other two, or all three tie. Reversing the $Q$ list changes $v$ to $-v$ and leaves the conclusion unchanged. The settings $(1,0)$ and $(-1,0)$ realize $ABC$ and $CBA$.

In II assign the desired ranks $-1,0,1$ to $A,B,C$ in any order. Call those ranks $a,b,c$. Set

$$
u=c,\qquad v=b.
\qquad (197.10)
$$

Since $a+b+c=0$, the second line of (197.9) gives exactly $(a,b,c)$. Every multiplicity in (197.7) is positive even at $M=2$.

If the middle of $Q$ belongs to $A$, interchange $A$ and $C$ and reverse the $P$ scale. The middle of $Q$ now belongs to $C$. Reverse the $Q$ scale if necessary to obtain II. Either reversal simply changes the sign of one permitted contrast. All four matchings with different middle events therefore admit every order. At $M=1$ only the neutral setting is permitted. $\square$

The six possible correspondences separate into two classes of sizes two and four. I need just one answer to decide how many strict orders I can read. Do the two twos belong to one event?

## 197.6 What did the pair counts lose?

I want to place both matchings before the same six references. Each reference must give a strict order in both columns. In II I want all six orders. I use $M=4$. Each triple gives the actual number of extensions of $A,B,C$.

| $(u,v)$ | I | Order | II | Order |
|:---:|:---:|:---:|:---:|:---:|
| $(1,0)$ | 30, 32, 34 | ABC | 30, 32, 34 | ABC |
| $(-1,0)$ | 34, 32, 30 | CBA | 34, 32, 30 | CBA |
| $(0,1)$ | 30, 32, 34 | ABC | 30, 34, 32 | ACB |
| $(0,-1)$ | 34, 32, 30 | CBA | 34, 30, 32 | BCA |
| $(-2,3)$ | 30, 32, 34 | ABC | 30, 38, 28 | CAB |
| $(2,-3)$ | 34, 32, 30 | CBA | 34, 26, 36 | BAC |

In both columns $A$ precedes $B$ three times, $A$ precedes $C$ three times and $B$ precedes $C$ three times. In I, the three references giving $A$ before $B$ are precisely the three giving $B$ before $C$. In II only the first row gives both. The size of the intersection in (197.4) has changed from three to one.

**Theorem 197.3.** The least common baseline for this comparison of I and II is four.

**Proof.** To read $CAB$ in II I require $u<-u-v<v$. Hence $u<0<v$. Put $a=-u$ and $b=v$. The requirements become

$$
b<2a,\qquad a<2b,\qquad a\ne b.
\qquad (197.11)
$$

The last requirement keeps I strict. At $M\leq3$ the only possible unequal positive pair, up to exchange, is $1,2$. It violates a strict inequality. At $M=4$ the pair $2,3$ works. The table supplies the other five orders. A larger baseline adds the same count to every entry. $\square$

Why did two suffice in Section 197.5? At $M=2$ I can read $CAB$ in II using $(-1,1)$. In I the same reference gives $(16,16,16)$. The new requirement is that the comparison remain strict in I as well.

I have counted each setting once. The calculation assigns no probabilities to the settings.

## 197.7 Must replacement preserve the middle?

In I the profiles satisfy an identity that I can read before choosing any extension multiplicities.

$$
x_A+x_C=(4,4,4,4)=x_B+x_B .
\qquad (197.12)
$$

Suppose a strict comparison $\prec$ is transitive and asymmetric. Suppose I may add any of these profiles to both sides of a strict comparison and preserve it.

**Lemma.** Whenever the comparisons of $B$ with both endpoints are strict, (197.12) puts $B$ between them.

**Proof.** If $x_B\prec x_A$ and $x_B\prec x_C$, addition and transitivity give $x_B+x_B\prec x_A+x_C$. Equation (197.12) would put a bundle strictly before itself. The same argument with the inequalities reversed excludes $B$ last. $\square$

Does recursive replacement alone require this stability under addition? Give the receiver a second question. How many ordered pairs of ways belong to the same class, allowing a way to be paired with itself? Count also, in a separately labeled class, each single way belonging to the first class. I obtain

$$
F(x)=\sum_{j=1}^4 x_j^2+x_1 .
\qquad (197.13)
$$

| Event | Profile in I | $F(x)$ | $F(x+(2,0,0,0))$ |
|:---:|:---:|---:|---:|
| $A$ | $(1,3,1,3)$ | 21 | 31 |
| $B$ | $(2,2,2,2)$ | 18 | 32 |
| $C$ | $(3,1,3,1)$ | 23 | 41 |

I read $BAC$ in the third column. Adding the same two ways to the first class of $A$ and $B$ reverses their order. A new way can pair with an old way. The number of new pairs therefore depends on what was already present.

Every replacement preserving the four counts preserves the answer to either receiving question. Both answers increase when I increase any one count. The test of separate extensions in (197.6) carries an additional requirement. It preserves strict comparisons under common addition.


## 197.8 Which orders can no reference give?

Let $x_e\in\mathbb N^k$ give the counts for a marked occurrence $e$. I now admit every common choice of $k$ positive integer multiplicities $w$, with $N_w(x)=w\cdot x$. Each comparison is finite. I allow the class multiplicities to vary independently. A particular receiver may permit only some of these settings.

**Proposition 197.2.** Two profiles give equal counts for every setting exactly when they are equal. Moreover,

$$
\begin{aligned}
N_w(x_A)<N_w(x_B)\quad &\text{for all }w>0\\
\Longleftrightarrow\quad x_A\leq x_B\quad &\text{and}\quad x_A\ne x_B ,
\end{aligned}
\qquad (197.14)
$$

where the inequality on profiles holds in every class.

**Proof.** Give every class one extension per way. Increase a single multiplicity by one. The change in the total recovers the count in that class. For strict precedence, a positive weighting preserves every componentwise inequality with at least one strict entry. If $A$ exceeds $B$ in one class, sufficient emphasis on that class puts $B$ first. Equal profiles tie. $\square$

Now propose an entire order $e_1,\ldots,e_n$. For each successive comparison write the signed difference $d_i=x_{e_{i+1}}-x_{e_i}$.

**Theorem 197.4.** With all positive integer settings available, the proposed strict order is impossible exactly when there are nonnegative integers $a_i$, at least one positive, for which

$$
\sum_{i=1}^{n-1} a_i d_i\leq 0
\quad\text{in every class}.
\qquad (197.15)
$$

For profiles of equal total, every such sum is zero in every class.

In I propose $BAC$. The two forward steps are $x_A-x_B$ and $x_C-x_A$. Take the first twice and the second once. The result is $x_A+x_C-2x_B=0$. Every single step can be read forward. No common reference can read both forward. The theorem says that, with all positive multiplicities available, repeated comparisons detect every such impossibility.

## 197.9 Why does repetition settle the question?

**Proof of Theorem 197.4.** Every positive weighting that makes all the steps positive makes any nonempty sum of those steps positive. This excludes (197.15). To prove the converse I first let the weights have either sign. Include one unit row per class among the rows $d_i$. Requiring a positive score on each unit row restores positivity of every weight.

For any finite collection of integer rows I claim that either one integer weighting makes every row strictly positive or a nonempty list of rows, with repetition allowed, sums to zero. I prove the claim by eliminating one column at a time.

With no columns, a single row already sums to zero. If there are no rows, every test passes. For the induction step retain the rows with zero in the chosen column. For every pair of rows $P,N$ with entries $a>0$ and $b<0$ there, also retain

$$
(-b)P+aN.
\qquad (197.16)
$$

Delete the now zero column. Any cancellation of retained rows expands to a cancellation of original rows. Otherwise the induction hypothesis supplies integer weights for the remaining columns. Call the contribution from those columns $c_i$ in row $i$.

A row with chosen entry $a_i>0$ requires the missing weight $z>-c_i/a_i$. A negative entry requires $z<-c_i/a_i$. Positivity of (197.16) says that every lower bound lies strictly below every upper bound. The zero entries already pass. Choose a rational $z$ in the resulting open interval, allowing an unbounded end, and clear denominators in the entire weighting.

Return to the enlarged collection. Unit rows alone cannot sum to zero. Removing them from a cancellation leaves precisely an obstruction (197.15). For equal-total profiles the sum of its components is zero, so each nonpositive component must vanish. $\square$

**Corollary 197.1.** Suppose a transitive, asymmetric comparison on all count bundles survives common addition and never puts a bundle before one it dominates componentwise. Every finite list of its strict comparisons admits one positive integer weighting.

**Proof.** Addition would carry a list witnessing (197.15) to a strict comparison with the final bundle no larger in any class. This contradicts the hypothesis. The proof of Theorem 197.4 applies to any finite list of requested pairs. $\square$

## 197.10 How many orders do two lists permit?

Give $P$ the marks $p_i=i$ and let $Q$ be a permutation $q_i$ of $1,\ldots,n$, with $n\geq2$. Take complements in $K=n+1$. Formula (197.6) becomes

$$
N_w(x_i)=2KM-K(u+v)+2(up_i+vq_i).
\qquad (197.17)
$$

For each integer choice of $u,v$ I can take $M$ large enough to keep all four multiplicities positive. I count each strict order once, however many settings give it.

**Theorem 197.5.** Let $m$ count the distinct ratios

$$
s_{ij}=\frac{q_j-q_i}{p_j-p_i},\qquad i<j .
\qquad (197.18)
$$

The number of strict orders is exactly $2m$.

**Proof.** Since $p_j-p_i>0$, the sign of the difference for a pair is the sign of $u+v s_{ij}$. List the $m$ ratios in increasing order. Exclude ties. The positive signs either occupy a nonempty initial segment or the complement of one. These possibilities include all positive and all negative. The sign at the smallest ratio separates the two families.

Each initial segment occurs. Choose a rational $r$ just above its last ratio and below the next, if there is one. Clear denominators in $r-s$ to obtain $u+vs$. Negate both contrasts to realize the complement. Distinct sign patterns differ on at least one pair of labels. Each pattern gives an order because all comparisons come from the same scores. Thus I obtain $m+m=2m$ orders. $\square$

For four marks I obtain the following distribution by enumerating the $4!$ matchings. The example in each row lists the $Q$ marks in $P$ order.

| Example | Distinct ratios | Strict orders | Matchings |
|:---|---:|---:|---:|
| $(1,2,3,4)$ | 1 | 2 | 2 |
| $(1,3,2,4)$ | 4 | 8 | 10 |
| $(1,2,4,3)$ | 6 | 12 | 12 |

With four events even six distinct ratios give only twelve of the twenty-four orders. The upper bound for $n$ events is $n(n-1)$. I obtained it by counting distinct changes in the comparison before giving a single mark a position in space.

## 197.11 What has to survive the next replacement?

Now give me records in which completion already has a direction. I retain the set of completed events and every observed single addition to that set. Can I replace $AB$ by $BA$ when I read the next event?

$$
H_1=\{ABCD,BADC\},\qquad H_2=\{ABDC,BACD\}.
\qquad (197.19)
$$

| Beginning | Completed set | Remainder in $H_1$ | Remainder in $H_2$ |
|:---:|:---:|:---:|:---:|
| $AB$ | $\{A,B\}$ | $CD$ | $DC$ |
| $BA$ | $\{A,B\}$ | $DC$ | $CD$ |

The two families have the same pairwise order counts, the same completed sets and the same possible single additions at every set. They have no complete record in common. From the completed set $\{A,B\}$ I can add either $C$ or $D$. If I keep only that answer, I recover all four records from either family.

**Theorem 197.6.** Let $H$ be a nonempty family of permutations of the same finite set of events. Starting at the empty set and ending at the full set, the observed single additions reproduce exactly $H$ if and only if

$$
xu,yv\in H,\quad S(x)=S(y)\quad\Longrightarrow\quad xv\in H,
\qquad (197.20)
$$

where juxtaposition joins records and $S(x)$ is the set completed in $x$.

**Proof.** The beginning of one admitted path and the remainder of the other fit at their common set. Exact reconstruction therefore requires (197.20).

Conversely, start with any admitted record. Suppose I have obtained the desired beginning. Some admitted record witnesses the next observed addition at that set. Exchange remainders there. The new admitted record extends the desired beginning by one event. Induction gives the proposed full record. $\square$

The question for recursive replacement is now explicit. Do the two beginnings admit exactly the same continuations? In $H_1$ the completed set has forgotten exactly the distinction I need in order to answer what can come next.


## 197.12 When does a ranking read time?

I can give the extension counts in Section 197.4 a temporal interpretation by specifying an oriented recurrence, a common origin and a rule relating each count to the reading of that recurrence at the event. A strictly increasing correspondence suffices for order. I would need a further calibration to give a duration in seconds.

Consider the uniform comparison in one direction in [Addendum 35, Sections 16–18 and 27–28](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-035-the-reference-boundary-occurs-before-lorentz-geometry.html). Suppose I have readings $Z_{+,i},Z_{-,i}$ against a common origin. For ordering purposes the positive weights $a,b$ in $aZ_{+,i}+bZ_{-,i}$ enter only through their ratio.

$$
T_i(r)=Z_{+,i}+rZ_{-,i},\qquad r=b/a>0 .
\qquad (197.21)
$$

Dividing the two weights by $\sqrt{ab}$ instead gives $e^{-\eta},e^\eta$, where $\eta=\tfrac12\ln r$. Both normalizations preserve every order. A common dilation of the weights also preserves every order while changing their product. A ranking therefore leaves the interval normalization open.

By (197.4), a proposed order works exactly when one positive $r$ satisfies every successive inequality

$$
\Delta Z_+ + r\,\Delta Z_->0 .
\qquad (197.22)
$$

Each pair gives a lower bound, an upper bound or a constant test. The differences are signed. I must use the intersection of all those conditions.

**Proposition 197.3.** Suppose at least two events all tie at one $r_0>0$ and their $Z_-$ readings are distinct. Exactly two strict orders occur as $r$ varies over the positive reals.

**Proof.** At the tie every reading equals a common $T_0$. Hence $T_i(r)=T_0+(r-r_0)Z_{-,i}$. On one side of $r_0$ I read the order of $Z_-$ and on the other its reverse. Both sides contain positive settings. $\square$

A change of reference within this comparison leaves the events fixed. Changing the recursive boundary can change what I count as one event. [Addendum 163, Sections 163.5–6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-163-the-ruler-and-the-clock-across-the-horizons.html) distinguishes these operations and states the additional reciprocity required for its physical representation.

## 197.13 How many orders can three flashes have?

In [*Why Euclidean General Relativity Is Superior*, Sections 1 and 3](https://philarchive.org/archive/NIEWEG), Jennifer Lorraine Nielsen proposes a geometry containing the possible temporal orderings together. I can ask a specific question of such a proposal. If three flashes are simultaneous in one reference and each pair can be read in either order, must every order of the three be possible?

Take the assignments in Section 197.1. I now choose a spatial representation with length unit $\ell>0$ and place the flashes at $\mathbf x_i=\ell(p_i,q_i)$. Assign all three the time zero in one inertial frame. In another inertial frame moving at velocity $\mathbf v$, the Lorentz transformation gives, up to a common offset,

$$
t_i'=-\frac{\gamma}{c^2}\,\mathbf v\cdot\mathbf x_i,
\qquad |\mathbf v|<c .
\qquad (197.23)
$$

**Proposition 197.4.** For any finite assignment in Section 197.10, the strict orders of the integer comparisons, allowing a sufficient baseline, are exactly the strict orders of the inertial times in (197.23).

**Proof.** For a strict count ranking choose $\mathbf v$ to be a sufficiently small positive multiple of $-(u,v)$. The times have the order of $up_i+vq_i$. Conversely, the finitely many strict inequalities of a frame ranking persist in an open neighborhood of the negative velocity. Choose a rational vector there and clear its denominators with a positive multiplier. The resulting integer contrasts give that ranking. $\square$

$$
\mathrm{I}\quad
\begin{array}{c|ccc}
Q\backslash P&1&2&3\\ \hline
3&\cdot&\cdot&C\\
2&\cdot&B&\cdot\\
1&A&\cdot&\cdot
\end{array}
\qquad\qquad
\mathrm{II}\quad
\begin{array}{c|ccc}
Q\backslash P&1&2&3\\ \hline
3&\cdot&B&\cdot\\
2&\cdot&\cdot&C\\
1&A&\cdot&\cdot
\end{array}
$$

In I the points lie on a line with $B$ in the middle. In II they form a triangle. I can give the flashes in II all six orders by varying the boost direction in the plane. Proposition 197.3 explains the restriction to two orders when all the changes depend on a single ratio about a common tie.

These are frame assignments to the flashes. Arrival of the light at a detector is a further event. The flashes are simultaneous in one frame in flat spacetime. The freedom to reverse these pairs concerns spacelike separation. Future-directed causal precedence is preserved under these frame changes. The calculation gives no general rule for foliations of curved spacetime.

## 197.14 Area before radius

Return to the six readings. Suppose I tell you every strict order you can obtain. Can you put the readings back together?

**Corollary 197.2.** For the three events in Section 197.1 at any $M\geq2$, the complete set of strict orders determines exactly whether the two middle marks belong to one event. The order read at the single known setting $(u,v)=(0,1)$ determines the entire matching.

**Proof.** By Theorem 197.2 the two matchings with a common middle both give precisely $ABC,CBA$. The other four give every order. At the stated setting (197.8) orders the $P$-labeled events by $q$ alone. Its first, second and third labels carry the marks $1,2,3$ at $Q$. $\square$

I can replace the two matchings with a shared middle by one answer to the question of which orders are possible. I can do the same with the other four. Ask instead which event received the three at $Q$. Within either class I can give you two different answers. What I have to retain depends on the comparison that receives the One.

This is the question I would put to an omnitemporal account. **Which readings belong to the same occurrence across the proposed orderings, and which comparisons can one reference satisfy together?** Changing the reference adds no occurrence. Reversing both contrasts reverses every strict order. The family alone selects neither a direction of time nor a metric signature.

The enclosure supplies the correspondence and the permitted extensions. Recursive replacement tells me which distinctions must survive when I carry those answers forward. I can read the line and the triangle after I have counted. The first distinction was already there when I asked whether the two twos belonged to one event.

### Sources and formal verification

[Gabow, Section 33](https://home.cs.colorado.edu/~hal/565notes.pdf#page=108) treats Gordan’s theorem of alternatives. Section 197.9 gives the integer argument by repetition. [Stanley](https://math.mit.edu/~rstan/papers/rel.pdf) and [Shapere and Wilczek](https://arxiv.org/abs/1208.3841) treat the geometry of event orderings.

The Lean companion proves the six numbered theorems and checks the order correspondence in Proposition 197.4 for bounded real projections. The clock interpretation and the physical use of (197.23) are assumptions of the comparison. The proof guide specifies each formal statement.

