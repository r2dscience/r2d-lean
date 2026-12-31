---
r2d_id: "addendum-262"
title: "R²D Addendum 262 — Two States Within Two States"
subtitle: "What can change while a muscle stays contracted?"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 262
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

**This is how I discovered R²D.**

A myosin head can bind to actin and detach many times during a single contraction.

How many times did the state change?

**For the myosin head, many times. For the muscle, zero.**

I start counting after the muscle has developed force. I stop before it relaxes. I can show you every change I counted in the myosin head, and you can still agree with me that the muscle stayed contracted the entire time.

## 262.1 What we saw in muscle

In 1998 my colleagues and I used electron paramagnetic resonance to study myosin in scallop muscle fibers. We attached a probe to the regulatory light chain of myosin and resolved two orientations. We saw both in relaxed muscle. We saw both in contracting muscle. Activation changed the fraction of heads in each orientation [1].

The next year we measured force and the distribution of myosin states simultaneously in active muscle fibers. We held the length fixed and varied the concentration of inorganic phosphate. Force changed while the fractions of heads in the states we could resolve remained nearly the same [2].

Had I measured only the distribution of myosin states, I would have missed a change in the muscle’s force. Had I asked only whether the muscle stayed contracted, I would have missed it, too.

Think about what that means. A muscle can stay contracted as its force falls. A head can detach from actin while the muscle continues to pull. In each case I can point to what changed and to what stayed the same.

**What was I counting as a change of state?**

That question led me from muscle to Recursively Realized Distinguishability (R²D).

[Addendum 4](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-004-enclosing-organization-occurs-before-myosin-switch-realization.md#L121-L155) gives the experimental starting point. [Addendum 165](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md#L66-L86) follows the development of the theory. You can work through the problem yourself with two fingers on the next figure.

<!-- page -->

![Figure 262.1. Choose a muscle state. Within it, distinguish a detached head from an actin-bound head. The paired drawings show the alternatives for one switch. Their sizes do not represent population fractions.](figures/Addendum262/R2D-Two-States-Within-Two-States.png)

<!-- page -->

## 262.2 How many times did the state change?

Put your finger on *Contracted muscle* in Figure 262.1. Keep it there. With your other hand, follow a single myosin head from detached to actin-bound and back. Do this three times.

Which finger moved?

The table is a worked example. Our spectroscopy measured populations of heads [1, 2]. Here we follow one head and keep a running count of changes in the last two columns.

| Observation | Myosin head | Muscle | Head changes | Muscle changes |
|:---:|:---|:---|---:|---:|
| 0 | Detached | Contracted | 0 | 0 |
| 1 | Actin-bound | Contracted | 1 | 0 |
| 2 | Detached | Contracted | 2 | 0 |
| 3 | Actin-bound | Contracted | 3 | 0 |
| 4 | Detached | Contracted | 4 | 0 |
| 5 | Actin-bound | Contracted | 5 | 0 |
| 6 | Detached | Contracted | 6 | 0 |

Seven observations give us six consecutive comparisons. The head changes state in all six. The muscle stays contracted in all six.

**Did I count one contraction or zero changes?** Both. We followed one sustained contraction. Throughout our interval the muscle stayed in one state. Add one observation of relaxed muscle at each end of the record. Now count the changes in the muscle column. You get two. The muscle entered the contracted state once and left it once.

## 262.3 Two ways to get zero

Cover the five middle rows. The head starts detached and ends detached. Comparing just those two observations gives zero changes. Uncover the rows. Now you count six.

Do the same thing for the muscle. Uncovering the rows leaves you with zero.

One zero disappeared when you restored the missing observations. **The other zero survived every observation you restored.**

That second zero is what interests me. It describes something the muscle preserved while the myosin head was changing.

<!-- page -->

## 262.4 What did the two theories describe?

**Mechanochemistry describes the state of the myosin switch.**

Is the head detached or bound to actin? The drawings show the corresponding positions of the lever arm. How long does the head stay attached? I can measure that time in milliseconds.

In our 2002 study we timed individual interactions between myosin and actin with a laser trap. In a separate experiment we measured how fast many myosin molecules moved an actin filament [3].

Could we predict the speed in the second experiment from the time we measured in the first? If the filament advanced a fixed distance per attachment time, halving that time would double the speed. We observed this inverse relationship at low ATP concentrations. At high ATP concentrations the relationship broke down [3].

**A. V. Hill describes the state of muscle.**

How fast does the muscle shorten against a load? How much heat accompanies shortening? Hill related force, shortening velocity and heat [4]. I selected *relaxed* and *contracted* for the figure. Within the contracted state alone, Hill’s description distinguishes a range of forces and velocities.

Hold the muscle at a fixed length while it generates force. Its shortening velocity is zero. Allow it to shorten against a lighter load. Its shortening velocity is now positive. In both cases I point to the right side of the figure.

**R²D describes both.**

When I change what I count, the units and the physical theory change. What do the motors share that allows me to relate these two descriptions? They act against a common load.

In 2000 David Thomas and I used a two-state model of the myosin interaction with actin to derive Hill’s equation. We treated the ensemble of motors acting together as the thermodynamic system [5]. In 2022 I described how to count the arrangements of a collection of molecular switches sharing a mechanical constraint [6].

[Addendum 261, §261.5](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-261-what-are-you-counting.md#L122-L146) works through the muscle equation. Knowing how many times a head attached during one second leaves a question unanswered. How many millimeters did the muscle shorten in that second? I need to know the load.

<!-- page -->

## 262.5 What makes the counting recursive?

First I ask which state the muscle occupies. There are two answers in the figure. I choose one of them, *contracted*. What I counted as one answer now defines the condition within which I ask my next question. Which state does a particular myosin head occupy? Again there are two answers.

This is the same move we made with the circles in [Addendum 261](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-261-what-are-you-counting.md#L33-L49). One of the things I counted becomes the boundary within which I count again.

The canon writes the multiplicity of an identity $i$ at a boundary $B_n$ as

$$
W_{n,i}=\left|\pi_n^{-1}(i)\right|.
$$

The classification $\pi_n$ specifies which realizations count together as that One. This is the starting point in [Part I, §3.2](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/canon/part-i.md#L356-L380). In the figure $W=2$ at each step. First I count muscle conditions. Then I count binding states of one head within a given condition. For a count of the compatible arrangements of many heads, see [Addendum 213](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-213-the-form-of-muscle.md#L24-L48).

**Two states. Six changes of state.** The head could switch a hundred times without acquiring a third state.

## 262.6 Why this is not coarse-graining

Make two copies of the table. On each copy add one observation at the beginning and one at the end. In all four new observations the head is detached.

On the first copy write *contracted* in both new muscle entries. On the second write *relaxed* in both. The two myosin columns now agree in every row. Count the changes of muscle state. **On one sheet you get zero. On the other you get two.**

Any rule that reads only the myosin column must give the same answer on both sheets. If both records are allowed, that rule must fail on at least one.

Once we specify what counts as the same muscle state, we can group complete records accordingly. That coarse-graining presupposes the distinction. R²D asks what the muscle can preserve as one molecular realization replaces another [7].

Look back at rows 0 and 1. *Actin-bound* replaces *detached*. *Contracted* persists. This is **recursive replacement**. Both rows remain in plain sight.

I began by asking what changed when a muscle contracted. Then I turned the question around.

**What could keep changing while the muscle stayed contracted?**

That is how I discovered R²D.

<!-- page -->

## 262.7 Proof guide

The figure lists each muscle condition once and each head state once within each condition. A record can revisit either state many times.

For a sequence of paired observations $x_0,\ldots,x_k$, let $f$ select the head state or the muscle state. Count one each time consecutive answers differ.

$$
N_f=\sum_{j=1}^{k}\mathbf{1}\{f(x_j)\ne f(x_{j-1})\}.
$$

**The zero test.** The count is zero exactly when every recorded answer agrees with the first. Delete an observation and a pair of changes may disappear. Deletion cannot increase the count. If two retained answers differ, some change must already have occurred between them.

**The return test.** Begin with a detached head during contraction. Add one actin-bound observation and one detached observation, keeping the muscle contracted. Each pair adds two changes for the head and zero for the muscle. By induction, $n$ such pairs give $2n$ and $0$, with both final states equal to their initial states.

**The two records.** With the extra observations in §262.6, each record contains $2n+3$ observations. The entire head sequence agrees, while the two muscle counts are $0$ and $2$. A function of a single input cannot return both values.

Lean checks the counting arguments for these records, including the case $n=3$. The experiments supply the physical interpretation. The construction assigns no durations, rates or probabilities to the observations.

## Sources and canonical connections

1. J. E. Baker et al. (1998). [A large and distinct rotation of the myosin light chain domain occurs upon muscle contraction](https://doi.org/10.1073/pnas.95.6.2944). *PNAS* 95, 2944–2949, Figs. 5 and 8.
2. J. E. Baker et al. (1999). [Mechanochemical coupling in spin-labeled, active, isometric muscle](https://pubmed.ncbi.nlm.nih.gov/10545366/). *Biophysical Journal* 77, 2657–2664.
3. J. E. Baker, C. Brosseau, P. B. Joel and D. M. Warshaw (2002). [The biochemical kinetics underlying actin movement generated by one and many skeletal muscle myosin molecules](https://pubmed.ncbi.nlm.nih.gov/11916869/). *Biophysical Journal* 82, 2134–2147.
4. A. V. Hill (1938). [The heat of shortening and the dynamic constants of muscle](https://doi.org/10.1098/rspb.1938.0050). *Proceedings of the Royal Society B* 126, 136–195.
5. J. E. Baker and D. D. Thomas (2000). [A thermodynamic muscle model and a chemical basis for A.V. Hill’s muscle equation](https://doi.org/10.1023/A:1005615925390). *Journal of Muscle Research and Cell Motility* 21, 335–344.
6. J. E. Baker (2022). [Thermodynamics and Kinetics of a Binary Mechanical System: Mechanisms of Muscle Contraction](https://doi.org/10.1021/acs.langmuir.2c01622). *Langmuir* 38, 15905–15916.
7. J. E. Baker and J. A. Ellsworth. R²D, [Part I, Appendix A, Definition 1](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/canon/part-i.md#L3452-L3480). See also [Addendum 5, §15](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-005-ensemble-replacement-occurs-before-muscle-scale-statehood.md#L522-L544) and [§25](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-005-ensemble-replacement-occurs-before-muscle-scale-statehood.md#L749-L761), and [Addendum 260, §260.2](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-260-what-are-the-ones-beneath-one-bit.md#L53-L75).

[Lean source for Addendum 262](https://github.com/r2dscience/r2d-lean/blob/main/Addendum262/R2D/Muscle.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum262/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum262/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addendum262/verification/verification.txt)
