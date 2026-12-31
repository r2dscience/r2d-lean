---
r2d_id: "addendum-260"
title: "R²D Addendum 260 — What Are the Ones Beneath One Bit?"
subtitle: "Enclosing multiplicity, recursive replacement and the meaning of a binary distinction"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 260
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

**Status** Author-approved for canon publication

## Abstract

Is myosin bound to actin? Suppose the answer is *no*. Is its relay helix straight or bent? Both shapes are compatible with that one answer. What counted as One in the first measurement admits two distinguishable realizations in the next.

This is the distinction between recursive counting and coarse-graining. In R²D the enclosing relationship determines which replacements preserve One. We prove that when those replacements define two classes, they determine the bit up to exchange of its labels. The number two alone cannot determine the classes. We then construct a coarse-grained description of the completed records and identify precisely what that description presupposes.

## 260.1 The switch we observed

In 1998, we used electron paramagnetic resonance (EPR) to resolve two orientations of a spin probe on the regulatory light chain of myosin in scallop muscle. The two populations were centered $36^\circ\!\pm5^\circ$ apart. Activation changed their relative populations while the centers stayed in place. A small change in the mean angle could therefore reflect a large change in a fraction of the heads.

Strong actin binding favored one orientation. The weak-binding population included both. Figure 260.1 illustrates two representative poses. Its first bit records whether the head is attached to actin. A probe angle by itself does not assign the attachment state of an individual head.

In a separate experiment on the myosin motor domain, Agafonov and colleagues resolved straight and bent relay helices with the same nucleotide analog bound. Both conformations occur off actin. One can therefore change the question **without changing the answer already obtained**.

Read down the detached branch of the figure. Distinguish the shape of the helix. Then, for a spin label on the bent helix, distinguish the two possible projections of its electron spin along the field. A computer can write any one of these answers as a single digit. Given only the digit 1, what did the instrument distinguish?

$$
\ln 2\quad\text{within}\quad\ln 2\quad\text{within}\quad\ln 2.
$$

The number recurs. At each boundary we establish anew which two possibilities it counts.

<!-- page -->

![Figure 260.1. A single answer becomes the condition for another question. The computer records a chosen answer. The drawing combines separate experiments and a possible spin measurement.](figures/Addendum260/R2D-What-Are-the-Ones-Beneath-One-Bit.png)

<!-- page -->

## 260.2 Why this is not coarse-graining

Keep two records of the same head. In the first, mark every attachment and detachment. In the second, mark every change between straight and bent. Consider an interval over which the helix changes shape twice and the head remains detached. This is a counting example, independent of how often either event occurs in an experiment.

What happened twice? A change of shape. How many attachments occurred? Zero. We can give the observer both records, at full resolution, and obtain exactly the same two counts. No averaging, loss of resolution or erasure of the helix record is required.

**What counts as a replacement has changed.** Replacing a straight realization by a bent one preserves the identity *detached*. The same substitution changes the identity *straight*. Both statements hold with every detail available. An attachment requires a relationship to actin. More detailed measurements of helix shape cannot, by their number alone, supply that relationship.

For comparison, a deterministic coarse-graining starts with a domain of fine records $\Omega$ and a specified map

$$
q:\Omega\longrightarrow I.
$$

The map groups records according to $q(x)=q(y)$. Retaining all of $\Omega$ is perfectly consistent with using this map. The issue is what supplies $q$. To count attachments, one must already specify what an attachment preserves or changes. A list of records and the instruction to divide it into two classes leave that decision open.

R²D starts with the enclosing relationship. At that boundary it defines the compatible realizations and the substitutions that leave One unchanged. A change of boundary can replace the unit of count itself. A transition at the helix boundary can realize persistence at the attachment boundary. There is no fraction of an attachment to add up.

The quotient we construct below is mathematically a coarse-graining of the specified domain. The claim of priority concerns the origin of the domain and the rule of equivalence. This is the direction of explanation in Axioms 3 and 4 of Part I. The next sections give it a mathematical test. We will supply the replacements and recover the reading. We will then supply the sizes of the classes, even the same four fine records, and show why they fail to recover the reading.

**A coarse-graining can represent the answer once we know what counts together. Recursive replacement addresses what makes those realizations count together in the first place.**

<!-- page -->

## 260.3 The two ones before the digit

Fix a boundary $B$. Let $X_B$ consist of the realizations compatible with it. Write $x\,E_B\,y$ when replacing $x$ by $y$ is specified to preserve the identity under consideration. Let $x\sim_B y$ mean that the two are connected by a finite chain of such pairs, traversed in either direction. Equality of readings is symmetric even when a physical process has a preferred direction.

Assume the specified pairs generate all the identifications intended for this question. A **complete reading** $f$ preserves exactly those identifications,

$$
f(x)=f(y)\quad\Longleftrightarrow\quad x\sim_B y.
$$

**Theorem 260.1.** A complete binary reading using both digits exists exactly when two witnesses $a,b$ satisfy

$$
a\not\sim_B b,\qquad
\text{for every }x\in X_B,\quad a\sim_B x\ \text{or}\ b\sim_B x.
$$

In that case every list containing one representative from each class has length two. The complete binary reading is unique up to interchanging 0 and 1.

**Proof.** Given the witnesses, assign 0 to the class of $a$ and 1 to the class of $b$. An overlap would connect $a$ to $b$. Coverage exhausts the domain. Every representative list must meet both classes and can meet each only once. Conversely, choose a preimage of each digit under a complete reading. The two preimages satisfy separation and coverage. Either choice of the digit for $a$ fixes the digit for $b$ and the reading everywhere. $\square$

**Corollary.** Every reading $g$ that preserves the specified replacements factors uniquely through the complete bit, even if $g$ takes values in a much larger set.

**Proof.** Equality propagates along each chain. Define $h(0)=g(a)$ and $h(1)=g(b)$. Then $g=h\circ f$, and both digits occur, so no other values of $h$ are possible. $\square$

These are the two *ones* beneath One bit. Each class counts once, however many realizations it admits. Together they constitute **One distinction**. The symbols 0 and 1 come last. One can exchange the symbols without changing a single admissible replacement.

For example, a laboratory can assign 1 to *attached* and a second laboratory can assign 0 to it. Their records agree after relabeling. A laboratory that assigns 1 to *bent* may have asked a different question altogether. To tell the difference, test which substitutions each laboratory counts as leaving its answer unchanged.

<!-- page -->

## 260.4 Which distinction does the number two select?

Return to the four positions of Addendum 259. Suppose all four realize the same enclosing answer. Two further questions divide them differently.

$$
\begin{array}{c|cccc|c}
 & A & B & C & D & \text{class sizes}\\ \hline
r & 0 & 0 & 1 & 1 & (2,2)\\
c & 0 & 1 & 0 & 1 & (2,2)
\end{array}
$$

Replace $A$ by $B$. The reading $r$ persists and $c$ changes. Replace $A$ by $C$ and the result reverses. We have held fixed the domain, the enclosing answer, the two digits, their frequencies under uniform sampling and the multiplicities of both classes.

**Proposition 260.2.** No rule supplied only with the class sizes and the proposed pair of realizations can decide whether the replacement preserves the reading in both examples. Neither binary reading is a coarse-graining of the other.

**Proof.** Such a rule must return opposite answers on the very same input $((2,2),A,B)$. If $c=h\circ r$, equality of $r$ at $A,B$ would force equality of $c$ there. The pair $A,C$ rules out $r=k\circ c$. Yet the joint record $(r,c)$ projects onto either reading. $\square$

The failure is general. Suppose a binary classification on at least three realizations uses both answers. Some distinct $x,y$ agree and some $z$ differs. Exchange $y$ with $z$, leaving $x$ fixed. This permutation preserves the bare set and its size but breaks the agreement between $x$ and $y$. Even allowing the names of the answers to switch cannot repair a change in who agrees with whom.

Now supply two elementary exchanges, $A\leftrightarrow B$ and $C\leftrightarrow D$. Their connected classes select $r$ up to reversal. One replacement test can distinguish the two proposed partitions even when their counts agree exactly.

**Which replacement preserves One?** The answer settles what the number leaves open. No increase in the precision with which we report $\ln 2$ supplies it.

<!-- page -->

## 260.5 What resets when the boundary changes?

In the notation of the canon, $W_{n,i}=|\pi_n^{-1}(i)|$ counts compatible realizations of one enclosing identity $i$. We must specify the units that enter this fiber. In the figure each local unit is a distinguishable alternative at the next reading. Write

$$
\mathcal A_B=X_B/{\sim_B}, \qquad W_B=|\mathcal A_B|.
$$

There are two maps here. The detailed record $x$ gives one local alternative $[x]_B$. The alternatives in $\mathcal A_B$ in turn all realize the fixed enclosing identity $i$. It is the fiber of this second map over $i$ that the figure counts. The first map may have fibers of quite different sizes. In the example on the next page, three terminal records realize one answer and one record realizes the other.

For example, replace every detailed record $x$ by any positive number of copies. Let $p$ send each copy to its original. If copies count together precisely when their originals do, the old reading composed with $p$ is still complete and still uses both digits. Changing the number of copies can change the weight of either answer while leaving $W_B=2$.

**Theorem 260.3 (recursive reset).** Let a parent reading $f:X\to\{0,1\}$ and a child reading $g:Y\to\{0,1\}$ each satisfy Theorem 260.1. A realization map $p:Y\to X$ places the child within answer $b$ when

$$
f(p(y))=b \quad\text{for every }y\in Y.
$$

Both local counts equal two. A change of the child bit can preserve the parent answer. The parent answer alone cannot determine the child bit.

**Proof.** Choose $u,v$ with $g(u)=0$ and $g(v)=1$. Then $p(u)\sim_B p(v)$, while $u,v$ are distinguished at the child boundary. A function of the fixed answer $b$ would have to send $b$ to both digits. Conversely, the constant function with value $b$ recovers the parent answer on this branch. One level lower, both earlier answers persist. $\square$

Take $X=Y=\{0,1\}$ with the identity reading at both boundaries. Set $p(0)=p(1)=0$. A **single** parent record now admits both child answers. No function of that record distinguishes them. One can build a larger joint record afterwards, but the extra distinction had to be supplied.

A single continuation is also possible. The enclosure by itself does not force a binary distinction. **What resets is the unit of count. Its value is two each time separation and coverage hold again.**

<!-- page -->

## 260.6 Three binary questions, four complete records

Follow only the questions drawn in Figure 260.1. Use 0 for the left answer and 1 for the right. Stop on the bound branch. On the detached branch, ask about the helix. Ask the spin question only after the answer bent.

$$
\begin{array}{cl}
1 & \text{bound to actin}\\
00 & \text{detached, straight}\\
010 & \text{detached, bent, spin down}\\
011 & \text{detached, bent, spin up}
\end{array}
$$

Stopping is a choice in the description. It makes no claim that further distinctions are physically absent. The last frame of the figure copies a selected answer into memory. Copying $b$ to $(b,b)$ still admits just two pairs.

**Theorem 260.4.** For any finite plan in which each question has two realized answers, the terminal words are distinct and no terminal word is a prefix of another. For $s$ questions in the whole tree there are $s+1$ terminal words. If no path is longer than $d$, there are at most $2^d$ words, with equality exactly when every path has length $d$.

**Proof.** A stop contributes one empty word and no questions. At a question, prepend 0 to every left word and 1 to every right word. The first symbol separates the two lists. Within either list the prefix claim follows by induction. The word counts add, while the question counts add with one extra question at the root. This gives $s+1$. Each child has budget $d-1$, so the two counts sum to at most $2^{d-1}+2^{d-1}$. Both must attain their bounds for equality. At a stop the bound is attained only with budget zero. $\square$

**Where coarse-graining enters.** Select a witness at every stop. On the way back up the tree, apply the realization map and prepend the corresponding bit. At each node, the first bit of the resulting word equals the reading of the mapped witness by Theorem 260.3. Thus every such finite construction admits a description by projection from complete records.

The plan generated the records we just projected. Their first digit can recover the attachment answer because that was the relationship used to construct the first split. Nothing about four terminal records alone selects that split.

<!-- page -->

## 260.7 What does one bit measure?

Let $B_0$ ask about attachment, $B_1$ about shape within detached, and $B_2$ about spin within detached and bent. Applying the logarithm to the local count at each boundary gives

$$
\ln W_{B_0}=\ln 2,\quad
\ln W_{B_1}=\ln 2,\quad
\ln W_{B_2}=\ln 2.
$$

**$\ln 2$ within $\ln 2$ within $\ln 2$.** The word *within* refers to the condition that remains satisfied as a new question becomes readable. We take a fresh logarithm of a fresh count each time. The input to the next logarithm is again 2.

Each question has a capacity of $\log_2 2=1$ bit, or $\ln 2$ nats. The complete plan shown admits four terminal answers and therefore has log-cardinality $\log_2 4=2$ bits. A plan that asks three binary questions along every path admits eight terminal answers. Multiplication requires both continuations at every step. Equal probabilities are a separate condition.

**Proposition 260.5.** If each local answer has conditional probability $1/2$, a word $w$ of length $k$ has probability $2^{-k}$. These probabilities sum to one. The Shannon entropy of the complete record in bits equals its mean length.

**Proof.** Multiply the conditional probabilities along a path. Give the root $2^d$ units for a depth budget $d$. At each question divide the incoming units equally. A stop at length $k$ receives $2^{d-k}$ units. The two child totals add back to the parent total, so induction gives total mass $2^d$. Divide by that total. For each word, $-\log_2(2^{-k})=k$. Weighting this equality by the word probabilities and summing proves the claim. $\square$

For the words $1,00,010,011$, the fair local weights are $1/2,1/4,1/8,1/8$. The mean number of binary answers is

$$
\frac12(1)+\frac14(2)+\frac18(3)+\frac18(3)=\frac74.
$$

If all four terminal words are equally likely, the entropy is two bits and the mean length of these particular words is $9/4$. The first answer is now bound only one quarter of the time. Neither probability law is inferred from muscle data.

**A bit has the same capacity in all four frames. What it takes to realize one of its answers changes at every boundary.** These are recursively realized distinctions. The computer stores a 1. The relationship we preserved tells us whether that 1 means bound, bent or spin up.

<!-- page -->

## 260.8 Proof guide and scope

The accompanying Lean 4.19.0 project uses the standard library. It checks 82 named theorems and supporting lemmas. The declarations below omit the common namespace prefix.

- **§260.3.** `Replacement.binary_criterion` and `Counts.count_iff_binary` link the two witnesses, the complete reading and the representative count. `Replacement.Split.unique_bit` and `Replacement.Split.unique_factor` give the two uniqueness results.
- **§260.4.** `Selection.crossed`, `Selection.no_count_rule` and `Selection.no_canonical_bit` test the two pairings and prove the general relabeling obstruction.
- **§260.5.** `MainResult.recursive_reset` proves equality for any numerical evaluation of the local count. Taking that function to be the natural logarithm gives the displayed equality. `Reset.two_enclosures` proves preservation through two changes of boundary.
- **§§260.6–260.7.** `MainResult.projects` proves the projection result. The modules `Tree` and `Weights` check the general bounds, the exact integer weights, the information in dyadic words and the two sampling calculations.

The proofs assume the specified identity-preserving replacements. R²D assigns physical priority to the enclosing relationship in Part I. The formal results determine what follows from that premise and what class sizes leave undecided. The biological identifications rest on the experiments. The conversion to nats and the interpretation of the weighted sum use the usual definitions of logarithm and entropy.

## Sources

- J. E. Baker and J. A. Ellsworth, [R²D Part I, Axioms 3–5](https://github.com/r2dscience/r2d-canon-publication/blob/main/canon/part-i.md#L4377-L4458). J. E. Baker, [Addendum 165](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md) on muscle, [177](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-177-what-did-boltzmann-count.md) on multiplicity, [178](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-178-information-and-recursive-replacement.md) on replacement and [259](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-259-from-boltzmann-to-the-absolute-shtuka.md) on the two readings of four positions.
- J. E. Baker et al. (1998). [A large and distinct rotation of the myosin light chain domain occurs upon muscle contraction](https://doi.org/10.1073/pnas.95.6.2944). *PNAS* 95, 2944–2949, Figs. 3–8.
- R. V. Agafonov et al. (2009). [Structural dynamics of the myosin relay helix by time-resolved EPR and FRET](https://doi.org/10.1073/pnas.0909757106). *PNAS* 106, 21625–21630.
- J. M. Muretta et al. (2013). [Direct real-time detection of the actin-activated power stroke within the myosin catalytic domain](https://doi.org/10.1073/pnas.1222257110). *PNAS* 110, 7211–7216.
- I. D. Sahu and G. A. Lorigan (2018). [Site-Directed Spin Labeling EPR for Studying Membrane Proteins](https://doi.org/10.1155/2018/3248289). *BioMed Research International*, 3248289.
- C. E. Shannon (1948). [A Mathematical Theory of Communication](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf). *Bell System Technical Journal* 27, 379–423 and 623–656, especially §6.

[Lean source for Addendum 260](https://github.com/r2dscience/r2d-lean/blob/main/Addendum260/R2D/MainResult.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum260/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum260/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addendum260/verification/verification.txt)
