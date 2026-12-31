---
r2d_id: "addendum-263"
title: "R²D Addendum 263 — Geometry Before Observation"
subtitle: "What the macrostate defines before the first snapshot"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 263
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
approval_date: "2026-12-31"
promotion_basis: "explicit_author_authorization_2026-12-31"
date: "2026-12-31"
canon_revision: "2026-09-25"
---

**Josh E. Baker** · December 31, 2026

**Status** Educational addendum · Author-approved for canon publication

## Abstract

Four places. Exactly two are filled.

**How many pictures must I take before there are six possible arrangements?**

**None.**

I can take a thousand pictures and see the same arrangement every time. I can also take six pictures and see every arrangement once. Either way, the multiplicity is six.

At the boundary of the whole row, “two filled” is one **macrostate**. A **microstate** is one way to realize it. The **multiplicity** counts how many arrangements can replace one another while that answer stays the same.

In Recursively Realized Distinguishability (R²D), the geometry describes how the permitted distinctions relate to one another. That relationship gives a snapshot its meaning.

**The macrostate defines the geometry before the first snapshot.**

**Canon**  [Part I, §1.0](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/canon/part-i.md#L43-L77) · [Addendum 167, §10](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-167-multiplicity-before-geometry.md#L373-L387) · [Addendum 112, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-112-sampled-multiplicity-before-thermal-fluctuations.md#L46-L136) · [Addendum 128, §11](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-128-the-hidden-torus-and-the-enclosing-well.md#L620-L651)

## 263.1 Six ways to say two

![Figure 1. Multiplicity before the circle. Six of the sixteen assignments put two filled marks in four places.](figures/Addendum263/R2D-01-Multiplicity-Before-the-Circle.png)

For a moment, let the number of filled places vary. Any of the four places can be open or filled. That gives me sixteen arrangements. I ask one question of each arrangement. **How many places are filled?**

Only one arrangement gives me zero. Four give me one. Six give me two. The heights of all five stacks are **1, 4, 6, 4, 1**. I can draw all five stacks before I take a picture.

Now lengthen the row to $2m$ places. Divide each height by the middle height, put the middle at zero, and space the readings $1/\sqrt{m}$ apart. The stacks approach a bell with a peak of one.

For four places the scaled area is $16/(6\sqrt{2})$. Its square is $32/9$. As the rows grow, the square of the area approaches $\pi$. We arrived at $\pi$ by comparing multiplicities before drawing a circle.

**Keep your eye on the six. We will open that middle stack again.**

**Canon**  [Addendum 198, §1](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-198-pi-before-radius.md#L28-L84) · [Addendum 206, §§1–2](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-206-pi-before-geometry.md#L26-L99)

## 263.2 Which pairs can occur?

![Figure 2. Same counts, different geometries. Allowing every pairing gives 256 assignments. Requiring an exact copy leaves sixteen.](figures/Addendum263/R2D-02-Same-Counts-Different-Geometries.png)

Give me two rows. Each by itself still gives the same five stacks. Now ask which arrangements of the second row can accompany each arrangement of the first.

**Allow every pairing.** Each of the sixteen arrangements can occur with any of the sixteen in the other row. That gives 256 pairs. At the center, six choices meet six choices, giving 36 pairs.

**Require an exact copy.** Each arrangement has just one partner. Sixteen pairs remain, six at the center. The two counts must now agree.

For long rows, the first rule gives circular contours of equal relative multiplicity in the scaled coordinates. The second confines all the readings to a line.

**The separate counts agree. What can occur together defines the geometry.**

**Canon**  [Addendum 206, §§1–2](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-206-pi-before-geometry.md#L26-L99) · [Addendum 167, §10](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-167-multiplicity-before-geometry.md#L373-L387) · [Addendum 261, §§1–3](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-261-what-are-you-counting.md#L33-L94)

## 263.3 The area gives us a ruler

![Figure 3A. Distinctions Before Continuity. At fixed area the same comparison yields 9, 101 and 405 distinguishable count pairs at three resolutions.](figures/Addendum263/R2D-03A-Distinctions-Before-Continuity.png)

Return to the first rule in Figure 2. Keep every count pair whose multiplicity is at least $1/e$ of the peak. Now count each qualifying pair once.

At the center of the four-place example, **36 paired arrangements give one count pair**. That pair receives one square. This is recursive counting. What counted as many at one boundary counts as one at the next.

Hold the enclosing area $A$ fixed. If it distinguishes $N$ pairs, each square has area $A/N$. Its side gives us the ruler step, $\sqrt{A/N}$.

With 4, 64 and 256 places per row, we keep 9, 101 and 405 pairs. Each increase gives a finer ruler. For this comparison the stepped outline approaches a circle.

**The limit smooths the outline. We have yet to put a single occupant in it.**

**Canon**  [Addendum 84, §6](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-084-paradox-as-boundary-projection.md#L244-L289) · [Addendum 198, §2](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-198-pi-before-radius.md#L85-L142) · [Addendum 167, §10](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-167-multiplicity-before-geometry.md#L373-L387)

## 263.4 Six ways. Three pictures.

![Figure 3B. Snapshots of multiplicity. All three records show two filled places. The occupied pairs are 1 and 3, 3 and 4, then 2 and 3.](figures/Addendum263/R2D-03B-Snapshots-of-Multiplicity.png)

Open the middle stack in Figure 1. The first picture shows places 1 and 3 filled. The second shows 3 and 4. The third shows 2 and 3.

Ask **how many** are filled and I give you the same answer three times. Ask **which two** and I give you three different answers. The six possibilities remain available throughout.

This is what “microstates do not fluctuate” means here. Each arrangement is a definite answer to “which two?” We sample different answers. The three pictures supply no path by which one arrangement became another.

At a boundary that resolves an exchange between pictures, I can count it as an event. Taking more pictures of the same four places is different from adding more places, as we did in Figure 3A.

**More places can give me a finer ruler. More pictures give me a longer record.**

**Canon**  [Part I, §1.0](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/canon/part-i.md#L43-L77) · [Addendum 105, §12](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-105-the-observational-inversion.md#L797-L860) · [Addendum 112, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-112-sampled-multiplicity-before-thermal-fluctuations.md#L46-L136)

## 263.5 A changing distance

![Figure 4. A rough edge, an exact rule. A fixed rule visits all 32 edge sites. The squared distance varies over each quarter of a lap.](figures/Addendum263/R2D-04-A-Rough-Edge-an-Exact-Rule.png)

This time I will give you the motion. Take the middle shape in Figure 3A. Of its 101 sites, 32 have an edge exposed. Start at the rightmost site on the horizontal axis. Move to the next edge site counterclockwise at every tick.

The first site sits five ruler steps from the center. At the fifth site, the coordinates are (4, 4). The squared distance in grid units has changed from 25 to 32.

The first eight readings are **25, 26, 29, 25, 32, 25, 29, 26**. The sequence repeats four times in a lap. I can predict every reading.

The distance varies because we follow a stepped boundary. A varying record alone cannot tell us that the occupant chose its next position at random.

**Figure 3B gave us pictures without a path. Here we specified every step.**

**Canon**  [Addendum 198, §2](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-198-pi-before-radius.md#L85-L142) · [Addendum 112, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-112-sampled-multiplicity-before-thermal-fluctuations.md#L46-L136)

## 263.6 One observation, one snapshot

![Figure 5. Geometry before observation. The bars show the long-run weights for zero, one and two filled places on the left. The diffraction pattern shows where 1,024 simulated detections landed.](figures/Addendum263/R2D-05-Geometry-Before-Observation.png)

**Before observation.** On the left, group the six arrangements by how many places are filled in the left half. Zero, one and two have multiplicities 1, 4 and 1. On the right, the preparation and apparatus fix a phase relationship. For fixed amplitudes, relative phase shapes the expected fringes.

**One observation.** Each picture is a microstate snapshot at its own boundary. On the left I see places 1 and 3 filled. On the right I see one orange spot. It tells me where the detector registered an event. It leaves the electron’s path unresolved.

**Repeated observations.** On the left, I choose one place on each side independently and uniformly, swap their contents and take a picture. That is one tick. I sort the pictures by how many places are filled on the left. The bars show the long-run weights **1, 4, 1**. Look back at the six arrangements above the bars. Four give me one on the left. Only one gives me zero and only one gives me two.

On the right, I sort the detections by where they land. The first orange spot is still there among the 1,024 simulated detections. Together they trace the fringes.

**What we call a distribution in statistics, we call a pattern in diffraction.** Both show how often each outcome occurs. The bars leave the order of the exchanges unresolved. The fringes leave the paths of the electrons unresolved.

**The macrostate defines the geometry before the first snapshot.**

**Canon**  [Addendum 107, §§4–5](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-107-possibilities-pull-probabilities-do-not-push.md#L122-L211) · [Addendum 99, §§4–5](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-099-born-rule-consistency-without-primitive-quantum-causation.md#L156-L265) · [Addendum 128, §11](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-128-the-hidden-torus-and-the-enclosing-well.md#L620-L651) · [Addendum 130, §§5–6](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-130-closure-recorded-occurrence-and-the-quantum-readability-horizon.md#L332-L430)

## 263.7 Change the clock. Shift the phase.

Change one condition in each column of Figure 5. What can we predict before the next observation?

### What changes in one second?

The middle bar in Figure 5 accounts for $4/6$ of the stationary distribution. If I see one filled place on the left now, how likely am I to see one again at the next tick?

Let $X_n$ count the filled places on the left at tick $n$. Start with one per side. Of the four equally likely exchanges, two keep the count at one. The others give zero or two. The chance of reading one again at the next tick is $2/4=1/2$.

Every arrangement with one on the left gives the same odds. From zero or two, the next count must be one. The present count suffices to predict the next probabilities. This is the Markov property.

After one second the chance of reading one is $1/2$ with one tick per second and $3/4$ with two. A return through either extreme counts.

$$
P(X_{n+2}=1\mid X_n=1)=\frac14(1)+\frac12\left(\frac12\right)+\frac14(1)=\frac34.
$$

**Canon**  [Addendum 107, §§4–5](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-107-possibilities-pull-probabilities-do-not-push.md#L122-L211) · [Addendum 112, §§2–4](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-112-sampled-multiplicity-before-thermal-fluctuations.md#L46-L136)

### What does a detector resolve?

With the apparatus fixed, I can keep recording dots. More detections make the distribution easier to estimate. The expected fringe positions stay the same.

At a given position the intensity $I$ depends on two coherent amplitudes $A_1$ and $A_2$ and their relative phase $\Delta\phi$. Shift one phase by $\pi$. With both amplitudes fixed, the interference term changes sign. Reinforcement becomes opposition.

$$
I=A_1^2+A_2^2+2 A_1 A_2\cos(\Delta\phi),\qquad \cos(\Delta\phi+\pi)=-\cos(\Delta\phi).
$$

I can predict the new pattern before the next dot. Phase represents the enclosing recurrence. We can read that relation in the fringes while each electron’s continuous path remains unresolved.

This illustrates the R²D quantum readability limit. The position–momentum bound also requires a translation rule and a physical scale of action.

**Canon**  [Addendum 81, §35](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-081-repeated-subordinate-closure-occurs-before-quantum-interference.md#L565-L575) · [Addendum 101, §3](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-101-the-enclosing-relation-before-quantum-representation.md#L153-L204) · [Addendum 207, §13](https://github.com/r2dscience/r2d-canon-publication/blob/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54/addenda/addendum-207-occupancy-before-observation.md#L433-L444)

**What did the first observation add?**

One occurrence to the record. The geometry already defined what could count as one.

## 263.8 Proof guide

**What is fixed?** The six arrangements are the entire class of four-place rows with two filled places. Repeating a picture changes the record length. A count of compatible arrangements still gives six. The two pairing rules in Figure 2 can even give identical normalized counts for each row separately while admitting different joint readings.

**What is added?** The Markov calculation specifies a uniform choice of one place on each side at each tick. Across the six equally weighted arrangements and four choices per arrangement, the 24 exchanges give 4, 16 and 4 outcomes with zero, one and two filled places on the left. The weights **1, 4, 1** therefore persist after an exchange. Starting with one filled place on the left, the two-tick calculation counts all sixteen possible pairs of choices. Twelve end with one filled place on the left. Four keep that count throughout. The clock determines how many choices occur in one second.

**What can be recovered?** If two compatible realizations have the same detector record and differ on a proposed distinction, every rule using that record alone must fail on at least one of them. This conditional statement about recovery does not assume a hidden electron path. The physical interpretation of phase and the observational boundary is given in [Addendum 101, §3](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-101-the-enclosing-relation-before-quantum-representation.html) and [Addendum 130, §§5–6](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-130-closure-recorded-occurrence-and-the-quantum-readability-horizon.html).

[Lean companion](https://github.com/r2dscience/r2d-lean/tree/main/Addendum263) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum263/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum263/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addendum263/verification/verification.txt) · [Counting notes](https://github.com/r2dscience/r2d-lean/blob/main/Addendum263/Notes/Counting-notes.txt) · [The limiting calculation in Addendum 198](https://github.com/r2dscience/r2d-lean/tree/main/Addendum198)
