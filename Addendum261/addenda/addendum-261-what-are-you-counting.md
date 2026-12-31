---
r2d_id: "addendum-261"
title: "R²D Addendum 261 — What Are You Counting?"
subtitle: "From circles within circles to the myosin switch and A. V. Hill’s muscle equation"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 261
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

I count five. You count three. Someone else counts six. We are all looking at the same figure. The red circle I counted as One is the boundary within which you counted three.

In muscle we can ask two different questions and get the same number both times. We distinguish two states of muscle, relaxed and contracted. We also distinguish two orientations of the myosin switch.

**What are the myosin switches doing in each state of muscle?**

## 261.1 Point to One

Find the red circle at the top of Figure 261.1. Rest your finger on its rim.

Count the red circles inside the blue one. You count the one under your finger once. Now count from that red boundary. You find three green circles. Pick any one of the three. From that green boundary you count six dots.

What happened to the red circle when you counted three? It went from being **one of the things counted** to **the boundary that defines what to count**.

The word *inside* has a precise meaning here. At each step count the alternatives immediately inside the selected boundary. All ninety dots remain in view. You can give all three answers without changing the magnification or concealing a single dot.

This is the point of [Part I, §3.2, “A Boundary Defines What Is Being Counted”](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L356-L380). A circle makes the relation visible on paper. In an experiment the boundary is the relationship that determines which differences matter to the measurement.

Try moving your finger between two dots in the same green circle. Did you change dots? Yes. Did you change green circles? No. Now move to a neighboring green circle within the same red circle. What changed this time? What stayed the same?

This is the point of recursive replacement in the canon [1]. The very change that distinguishes two realizations in one count can preserve One in the enclosing count.

**Recursive counting does not change. What we count does.** When we go from a myosin switch to a contracting muscle, the units and the physical theory change with the question. R²D describes what myosin mechanochemistry and A. V. Hill’s muscle theory each count.

<!-- page -->

![Figure 261.1. The blue boundary counts five red circles. Each red boundary counts three green circles. Each green boundary counts six dots. Follow one red circle from the first count into the second.](figures/Addendum261/R2D-What-Are-You-Counting.png)

<!-- page -->

## 261.2 What would you count to get ninety?

The canon writes the multiplicity of a specified identity $i$ at boundary $B_n$ as

$$
W_{n,i}=\left|\pi_n^{-1}(i)\right|.
$$

In words, fix what is to count as One. Count the compatible ways of realizing that One. The classification $\pi_n$ tells us which realizations belong together [1].

In the figure each circle directly inside the selected boundary represents one compatible alternative. Moving down one level changes which alternatives enter the count.

| Identity held fixed | What counts as one alternative? | Count |
|:---|:---|---:|
| The blue circle | One red circle | 5 |
| One red circle | One green circle in that red circle | 3 |
| One green circle | One dot in that green circle | 6 |

**How many dots are in the red circle under your finger?** Eighteen. The answer three counted green circles. The answer eighteen counts dots. Both answers refer to the very same red circle.

To locate a dot in the whole figure, give its red circle, its green circle within that red circle, and its place within the green circle. Every dot has exactly one such address. Every address is occupied once. There are

$$
5\times 3=15\ \text{green circles},\qquad 15\times 6=90\ \text{dots}.
$$

The multiplication works because *every* red circle contains three green circles and *every* green circle contains six dots. This is the common unit of [Addendum 172, §172.7](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/addenda/addendum-172-what-does-multiplication-preserve.md#L188-L201).

## 261.3 Can the numbers put the circles back?

Mark two dots $A$ and $B$ in one green circle. Mark $C$ in a neighboring green circle inside the same red circle. Exchange the positions of $A$ and $C$, keeping their names with them.

Every count in the table survives. So do eighteen and ninety. Yet $A$ and $B$ belonged together before the exchange and now they do not. A rule given only the counts and the names $A,B$ would have to give two answers to the same input.

A coarse-graining can record which marked dots share a circle once the assignment is specified. The counts alone cannot supply that assignment. This is the distinction developed in [Addendum 260, §§260.2–260.5](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/addenda/addendum-260-what-are-the-ones-beneath-one-bit.md#L53-L158).

<!-- page -->

## 261.4 Two states within two states

At the muscle boundary, select two of the conditions we studied, **relaxed** and **contracted**. Here contracted means actively generating force. The muscle can be held at fixed length.

At the molecular boundary, ask which orientation the myosin light chain domain occupies. If the two molecular states simply corresponded one for one to the two muscle states, a relaxed muscle would show one orientation and a contracting muscle the other.

**We found both orientations in both states of muscle.**

In 1998 my colleagues and I used electron paramagnetic resonance to resolve two orientations of a probe on the regulatory light chain of myosin in scallop muscle fibers [2]. Their central angles differed by $36^\circ\pm5^\circ$. Activation changed the fraction in each orientation while the central angles stayed the same.

| Muscle condition | First orientation ($74^\circ$) | Second orientation ($38^\circ$) |
|:---|---:|---:|
| Relaxed | 50% | 50% |
| Contracted | 33% | 67% |

The angles give the fitted centers of the probe orientations relative to the muscle fiber axis. The fraction in the second orientation rose from $0.50\pm0.02$ to $0.67\pm0.03$. The table gives the central estimates and their complements. The shift of 17 percentage points measures redistribution. It tells us neither which heads switched nor how often they did so.

**Try to identify the muscle state from one head.** Suppose I tell you that the probe is in the second orientation. Was the muscle contracted? That orientation was also present in relaxed muscle. Conversely, knowing that the muscle was contracted leaves both orientations possible for a particular head.

The mechanochemical interpretation explains why. Both orientations occur in the weak-binding population. Strong actin binding favors the second orientation. Activation can shift the balance toward that orientation without putting every head into it [2, 3].

Here the two counts happen to agree. **Two muscle states. Two molecular orientations within each muscle state.** In the mechanochemical model, a head can switch while the muscle stays contracted. This is the counterpart of moving between two dots while remaining in one green circle.

The three colors illustrate the counting relation. Five, three and six belong to the drawing. In the experiment, two orientations count as two alternatives within either muscle condition. Counting the compatible arrangements of *all* the heads asks a different question [3].

<!-- page -->

## 261.5 When the units and the physical theory change

**The myosin switch is a question of mechanochemistry.** Which change of molecular configuration accompanies actin binding and phosphate release? We can measure the angle of a probe in degrees and the rate of a transition in inverse seconds. One angle describes a configuration. A rate describes repeated transitions [2, 3].

**A. V. Hill asked a different question about the whole muscle.** How fast does it shorten against a load? How much heat accompanies shortening? Here we measure force $F$ in newtons, shortening velocity $V$ in metres per second and power in watts [4]. In the canon’s notation, Hill’s equation reads

$$
(F+a_H)(V+b_H)=(F_0+a_H)b_H.
$$

Here $F_0$ is maximum isometric force. Hill’s $a_H$ has units of force and $b_H$ has units of velocity. This equation describes a muscle. It assigns no shortening velocity to an individual lever-arm rotation.

**What connects the two descriptions?** In 2000 David Thomas and I related the chemistry of the myosin working transition to Hill’s equation [5]. The canon describes that connection in terms of recursive counting [6]. Let $d$ be a mechanical interval and $r$ the normalized local recurrence rate. For a given Hill curve take $a_H$ and $b_H=dr$ as constants. Expand the left side, subtract $(F+a_H)b_H$ from each side and substitute $dr$ for $b_H$. This gives

$$
(F_0-F)\,dr = FV + a_H V.
$$

The left side pairs the difference in force with a local distance per unit time. The right side separates external mechanical power $FV$ from the shortening-associated heat rate $a_H V$. Every term has units of power. The local quantity $dr$ and the enclosing shortening velocity $V$ even have the same units. **Are they the same velocity?**

Hold the active muscle at maximum isometric force. Then $F=F_0$, so $(F_0+a_H)V=0$. Since $F_0+a_H>0$, $V=0$. Local chemical turnover can continue. The muscle sustains force without shortening. External power and shortening heat vanish in this relation. Maintenance heat can remain [3].

Changing metres to millimetres would leave Hill’s question intact. Changing from the recurrence of a myosin switch to the shortening of a muscle changes the question itself. The relationship that connects them contains the load. Counting more molecular transitions cannot supply that missing measurement.

<!-- page -->

## 261.6 What the theories count

Myosin mechanochemistry describes the molecular switch. Hill’s theory describes the mechanics and energetics of muscle. R²D asks of each theory what counts as One, which changes preserve that One, and what the enclosing measurement can distinguish.

The same question runs through the canon’s descriptions of quantum theory, thermodynamics and gravitation. Consider a spectral frequency in hertz, a thermodynamic entropy in joules per kelvin and a horizon area in square metres. R²D reads frequency as recurrence per unit time. Thermodynamics gives logarithmic multiplicity the units of entropy, $\Sigma=k_{\mathrm B}\ln W$. At a black-hole horizon the canon reads logarithmic multiplicity through area, $\ln W_H=A_H/(4\ell_P^2)$, where $\ell_P$ is the Planck length [7].

The quantities, the units and the physical theories change. The relation between One and its compatible realizations recurs.

**What are you counting?** Before you answer with a number, point to the boundary that tells you what would count as one more.

## 261.7 Proof guide

Lean checks the following arguments given the nesting in the figure, the reported fractions and the stated physical calibration.

- **Figure 261.1.** The same rule gives 5, 3 and 6. Each of the ninety addresses occurs once. Exchanging two marked dots preserves every local count while changing which dots belong together.
- **Muscle.** Both orientations have positive reported fractions in both conditions. No single orientation identifies the muscle condition with certainty, and no condition selects one orientation for every head.
- **Hill’s equation.** Distributivity and cancellation give the two equivalent forms. At maximum isometric force the balance permits local recurrence with zero shortening.

## Sources and canonical connections

1. J. E. Baker and J. A. Ellsworth. R²D Part I, [§2.5](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L259-L267), Appendix A, [Definition 1](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L3452-L3480), [Definitions 7–8](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L3560-L3592) and [Axioms 3–4](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L4377-L4429).
2. J. E. Baker et al. (1998). [A large and distinct rotation of the myosin light chain domain occurs upon muscle contraction](https://doi.org/10.1073/pnas.95.6.2944). *PNAS* 95, 2944–2949, Figs. 3–6.
3. J. E. Baker. Addendum 165, *Muscle Contraction*, [§165.2, myosin](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md#L88-L105) and [§165.8, Hill’s equation](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/addenda/addendum-165-muscle-contraction-the-experimental-origin-of-r2d.md#L324-L377).
4. A. V. Hill (1938). [The heat of shortening and the dynamic constants of muscle](https://doi.org/10.1098/rspb.1938.0050). *Proc. R. Soc. Lond. B* 126, 136–195.
5. J. E. Baker and D. D. Thomas (2000). [A thermodynamic muscle model and a chemical basis for A.V. Hill’s muscle equation](https://doi.org/10.1023/A:1005615925390). *J. Muscle Res. Cell Motil.* 21, 335–344.
6. R²D Part II, [§§11.24–11.25, the muscle calibration](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-ii.md#L5819-L5861), and [§16.18, isometric muscle](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-ii.md#L8230-L8256).
7. R²D Part I, [§7.13](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-i.md#L3291-L3299). Part II, [§7.3](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-ii.md#L3219-L3240). Part III, [§§10.2–10.4](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-iii.md#L4759-L4803). Part IV, [§1.23](https://github.com/r2dscience/r2d-canon-publication/blob/5378ccb7fe43781ab7bfb312abb0dbe24614d507/canon/part-iv.md#L737-L757).

[Lean source for Addendum 261](https://github.com/r2dscience/r2d-lean/blob/main/Addendum261/R2D/Figure.lean) · [Proof guide](https://github.com/r2dscience/r2d-lean/blob/main/Addendum261/PROOFS.md) · [Theorem index](https://github.com/r2dscience/r2d-lean/blob/main/Addendum261/THEOREMS.md) · [Verification record](https://github.com/r2dscience/r2d-lean/blob/main/Addendum261/verification/verification.txt)
