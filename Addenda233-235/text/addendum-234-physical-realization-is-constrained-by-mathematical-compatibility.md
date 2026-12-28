---
r2d_id: "addendum-234"
title: "R²D Addendum 234 — Physical Realization Is Constrained by Mathematical Compatibility"
subtitle: "The Distinctions a Physical System Must Preserve"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 234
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

What must be measured in a muscle to specify its force? A count of the myosin heads occupying each resolved biochemical state is a natural place to begin. If two preparations give the same count and require different forces under the same test, that count cannot be the complete mechanical state. We give the exact mathematical criterion, distinguish a change of experimental conditions from a matched test and calculate the minimum number of states for four different questions about the same recurrence.

### The measurement that motivated R²D

In 1999, [Baker and colleagues](https://pubmed.ncbi.nlm.nih.gov/10545366/) measured isometric muscle force and the distribution of myosin states simultaneously by combining mechanical recording with electron paramagnetic resonance. As inorganic phosphate varied, force changed while the resolved biochemical fractions remained approximately invariant. [Addendum 165](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md#L108-L120) places the observation in the development of the chemical thermodynamic model.

The immediate issue is the argument of a proposed equation of state. Suppose the resolved occupancy $u$ determines force through one relationship $F=f(u)$ across this range of conditions. Equal $u$ would require equal force. A calculation involving a million individual heads still has the same limitation if the only variable it retains is $u$.

The phosphate concentration changed. A model given both occupancy and phosphate therefore receives two different inputs. The experiment bears differently on those two proposals. It also leaves open distinctions that the spectroscopic reading did not resolve.

### The physical question

Addendum 233 identified what an enclosing comparison can determine before any alternative is occupied. Here we proceed from the measurements. We ask which distinctions any adequate state must carry across a specified point in the experiment, called the **cut**. Every proposed state can be tested against the same requirement.

## 234.1. When a state is sufficient for prediction

Let $h$ be the history of a preparation up to the cut. Let $z$ specify the test applied from that point and the outcome to be compared. Write $P(h,z)$ for the required response. A reading $r(h)$ proposes to carry everything needed from the past. Any externally supplied conditions available after the cut belong in $z$.

**Theorem 234.1.** On the states that can actually be attained, a response rule $f$ satisfying

$$
f(r(h),z)=P(h,z)\quad\text{for all } h,z
\qquad (234.1)
$$

exists if and only if

$$
r(h)=r(k)\ \Longrightarrow\
P(h,z)=P(k,z)\quad\text{for every }z.
\qquad (234.2)
$$

**Proof.** Equal arguments give equal outputs. Conversely, for each attained state choose any history attaining it. Use that history's responses to define $f$ at the state. Equation (234.2) guarantees the same answer for every choice. $\square$

![Two histories have the same reading at the cut but produce different responses to a common test.](figures/addenda-233-235/cut.png)

**Corollary 234.1.** A single failure of (234.2) excludes every deterministic recoding of $r$. If an expanded state $(r,b)$ succeeds, then $b(h)\ne b(k)$ for the offending pair.

**Proof.** A function of the same input still gives the same value. If $b$ also agreed, the expanded state would repeat the failure. $\square$

This is Theorem 233.2 with $h$ as candidate, $r(h)$ as observation and $P_h$ as target. The physical application is specific. The responses must be required under the stipulated conditions, and the reading must be proposed as sufficient for those responses. Even a complete record of the past visible to one instrument may fail this test.

## 234.2. What a matched measurement can establish

Suppose the two observations are $a$ and $b$ in common units. Allow absolute deviations $e$ and $f$ from a proposed common prediction $x$.

**Proposition 234.2.** The observations admit a common prediction precisely when

$$
|a-b|\le e+f .
\qquad (234.3)
$$

**Proof.** The triangle inequality gives necessity. For sufficiency, take the larger of the two lower endpoints $a-e$ and $b-f$. Under (234.3) it lies in both intervals. The proof also works in scaled integer units. $\square$

For illustration only, consider readings $100\pm2$ and $93\pm3$. Their separation is seven and the radii sum to five. At identical inputs no deterministic common prediction meets both tolerances. With $95\pm3$ in place of $93\pm3$, a common value of 98 works. The numbers are illustrative.

### Matching an input is a separate requirement

An unresolved change in occupancy can still matter. Suppose the true occupancies differ by at most $\delta$ and a proposed response law has a justified sensitivity bound $|F(u)-F(v)|\le L|u-v|$. Then a necessary condition is

$$
|a-b|\le e+f+L\delta .
\qquad (234.4)
$$

Insert the two predicted values between the observations and apply the triangle inequality. With no bound on sensitivity, a small unresolved difference in a continuous input can correspond to a large difference in the output. Equation (234.3) applies directly to an explicitly discrete state, such as the reported occupancy bin, if the proposal assigns one value to that bin.

For a stochastic account take the response to be a specified probability law or a prespecified statistic such as mean force. Two trials with different outcomes can share a law. Deciding whether the responses differ requires uncertainty estimates appropriate to repeated observations. The exact interval calculation assumes defensible error bounds. It supplies no sampling model.

## 234.3. A test of the muscle interpretation

The [1999 observation](https://doi.org/10.1016/S0006-3495(99)77100-6) concerns force across chemical conditions. A stronger experiment would ask whether earlier conditions still matter when the present test is common. The two questions place the cut in different locations.

### Across conditions

Compare the force assigned to one resolved occupancy under different phosphate conditions. This tests a proposal that the occupancy reading by itself specifies force across the comparison. In the chemical thermodynamic account, the common mechanical constraint and the chemical conditions enter the ensemble relationship. A molecular state fraction can stay nearly fixed as the chemical and mechanical balance changes.

The enclosing count has experimental content here. The fraction of occupied states answers how the preparation was distributed among the classes we distinguished. To identify the alternatives accessible under a changed constraint, we need a comparison that responds to that constraint.

### After a common cut

Consider two histories that differ in an earlier condition. At the cut, match the measured occupancy, present chemistry, length and any other quantities the proposed state treats as sufficient. Specify one common subsequent mechanical test. A prespecified response might be the mean force at a stated delay, or the mean change from a matched initial force. In the second case match initial force as well.

If one required response differs beyond the allowances in §234.2, every adequate description must distinguish those preparations somewhere. A model that carries only the matched inputs fails. Calculating an extra variable solely from those inputs cannot help. A retained difference in the surrounding conditions, an unresolved molecular distinction or a different state of mechanical constraint would each need its own independent evidence.

If the responses agree, the proposal survives that test. Establishing sufficiency throughout the proposed domain requires agreement on every required continuation.

**The limit of the inference matters.** A successful separation establishes a missing distinction. R²D's attribution of that distinction to an enclosing relationship makes a further scientific commitment. It must specify the relationship and correctly anticipate which changes of condition alter the response. The matched comparison above is a proposed test. The 1999 measurements addressed the first comparison.

## 234.4. The minimum for a specified comparison

For each preparation write $P_h$ for its entire row of responses to the designated tests. Include a separate answer for unavailability if the ability to carry out a proposed ending is itself part of the comparison.

**Theorem 234.3.** Every sufficient state has a unique map from its attained values onto the attained rows. The rows suffice. Any further identification of distinct rows fails. If there are $D$ rows and arbitrary encodings in $K$ states are permitted, an encoding and response rule exist exactly when $K\ge D$.

**Proof.** Send $r(h)$ to $P_h$. Theorem 234.1 makes the map well defined and fixes it on every attained state. Evaluation of the row at $z$ gives the required answer. Merging two distinct rows fails on a test on which they differ. Choosing one history per row therefore requires $D$ different states. Conversely, give each row a separate state and read the required entry. $\square$

This strengthens the use of the cut in [Addendum 232](https://github.com/r2dscience/r2d-canon-publication/blob/73043ad90cc5ba8f5c2ae86acf38aa86babf6170/addenda/addendum-232-what-must-a-fixed-area-distinguish.md#L43-L63). Two physical descriptions of the same preparation can have different variables and different numbers of states. They must still carry this common comparison if they answer the same tests. A capacity bound alone does not supply a mechanism that reaches and updates those states.

### One change, several returns

On a circle of three places, transfer one count from place 0 to place 1, repeatedly. The net advance closes after three transfers. The changes at each place first form pairs after two. Both conditions first hold together after six.

![The displacement returns every three transfers and the parity pattern every two. Both return after six transfers.](figures/addenda-233-235/repeat.png)

The entries are changes from a starting table with sufficient counts. No history assigns a persistent identity to the count transferred.

## 234.5. One, three, four or twelve states

Allow any transfer between the three places. For a change $x=(x_0,x_1,x_2)$ of total zero, record

$$
d(x)=x_1+2x_2\pmod3,\qquad
v(x)=(x_0,x_1,x_2)\pmod2.
$$

There are three displacements and four possible parity patterns $000,110,011,101$. All twelve combinations occur. A single transfer on a given pair realizes either nonzero displacement with that pair odd. Repeating a transfer gives either nonzero displacement with all changes even. Two transfers from the third place to the other two give zero displacement with that pair odd. The unchanged table completes the list.

![For the beginning with displacement 1 and parity 110, four endings close the turn, three close the pairing and one closes both.](figures/addenda-233-235/grid.png)

**Theorem 234.4.** The minimum number of intermediate states is one for the existence of some joint completion, three for deciding which endings close the displacement, four for deciding which restore all pairs and twelve for deciding which do both.

**Proof.** Every beginning has an inverse, so the existence answer is constant. For a beginning $(d,v)$ an ending $(e,w)$ closes the displacement exactly when $e=-d$ and completes the pairs exactly when $w=v$. Every ending record is available. Unequal required components are separated by an ending and equal ones give identical answers. Apply Theorem 234.3. $\square$

A single yes-or-no question at the end can require twelve distinctions at the cut. The difference between “some ending works” and “this ending works” is the difference between one state and twelve. The table of possibilities determines the minimum before a physical system occupies a single state.

## 234.6. Two irreducible ways to continue

Join two changes by adding their displacements modulo three and their parities component by component modulo two. Rotating the three places preserves displacement and cycles the three nonzero parity patterns.

**Theorem 234.5.** Suppose equality of records survives every common added change and every common rotation. On these twelve records there are exactly four possible classifications up to names.

![The joint classification with twelve states reduces either to three displacement states or to four parity states. Their only common reduction is constant.](figures/addenda-233-235/choices.png)

**Proof.** The changes identified with zero form a subgroup. Indeed equality survives translation, so any two equivalent records differ by such a change, and conversely. The subgroup is closed under rotation.

For any $(d,v)$ in the subgroup, three copies give $(0,v)$ and four copies give $(d,0)$. A nonzero displacement generates all three displacements. Rotations of any nonzero parity pattern exhaust the three nonzero patterns. Each component therefore disappears entirely or survives intact. The four choices are attained by the classifications of §234.5. $\square$

Neither of the intermediate classifications admits a further nonconstant reduction satisfying both requirements. They have different sizes and their only common reduction is constant. Each can support another replacement indefinitely by the same addition rule.

### The significance for physics

A physical account has freedom in what carries the answers. Its freedom ends where a required comparison can distinguish two preparations. Recursive replacement alone leaves open which comparisons a physical system sustains. Once that question has an experimental answer, the minimum becomes a mathematical consequence. Addendum 235 derives such a minimum for prime recurrence.

**Formal verification.** Lean verifies the state criterion, scaled-integer error bounds, capacity, transfer cycles and four classifications. The muscle observations and proposed matched comparison are outside the formal model.
