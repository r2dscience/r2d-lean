# R²D Formal Foundations

**[Version 0.1.0](https://github.com/r2dscience/r2d-lean/releases/tag/v0.1.0)** · Josh E. Baker · Lean 4.19.0 · [DOI 10.5281/zenodo.25457718](https://doi.org/10.5281/zenodo.25457718)

An enclosing identity can persist through replacement even when its occupied expression changes. This collection formalizes the distinction in Lean. It studies which additional comparisons determine occurrence, occupancy, efficiency, recurrence and background growth in finite models of recursively realized distinguishability (R²D).

**[Read the eight-page report](PartI/R2D-Six-Postulates.pdf)** · [Follow the proofs](PartI/SixPostulates.md) · [Browse the theorem index](Index.md) · [Check the release](#verify-locally)

## Addenda 264–266 · Enclosing multiplicity and the Ising model

[Lean project](Addenda264-266/README.md) · [Proof guide](Addenda264-266/PROOFS.md) · [Theorem index](Addenda264-266/THEOREMS.md) · [Axiom audit](Addenda264-266/verification/axioms.log) · [Coefficient check](Addenda264-266/verification/authors-comparison.log) · [Checksums](Addenda264-266/SHA256SUMS)

The three papers of January 1, 2027 follow a single comparison from the count of compatible replacements to the Ising Hamiltonian and the pressure polynomials. The interaction geometry is specified. The Lean 4.19.0 project checks **152 public theorems and supporting lemmas**. The counts below group each declaration by its source module.

| Canon paper | Lean source | Theorems and lemmas |
| --- | --- | ---: |
| [264 · What Makes Two Replacements Interact?](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-264-what-makes-two-replacements-interact.md) | [A264](Addenda264-266/R2D/A264.lean) · [Support](Addenda264-266/R2D/Support.lean) · [Inversion](Addenda264-266/R2D/Inversion.lean) | 34 |
| [265 · The Ising Hamiltonian from Enclosing Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-265-the-ising-hamiltonian-from-enclosing-multiplicity.md) | [A265](Addenda264-266/R2D/A265.lean) · [Exchange](Addenda264-266/R2D/Exchange.lean) · [Energy](Addenda264-266/R2D/Energy.lean) | 49 |
| [266 · The Arithmetic of Enclosing Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-266-the-arithmetic-of-enclosing-multiplicity.md) | [Filter](Addenda264-266/R2D/Filter.lean) · [Division](Addenda264-266/R2D/Division.lean) · [Arithmetic](Addenda264-266/R2D/Arithmetic.lean) · [Rows](Addenda264-266/R2D/Rows.lean) · [Moment](Addenda264-266/R2D/Moment.lean) · [Tail](Addenda264-266/R2D/Tail.lean) · [Limit](Addenda264-266/R2D/Limit.lean) | 69 |

The rooted computation reproduces all 168 coefficients through order twelve. Lean verifies the integer identities from the computed density rows and proves convergence under the stated bounds. The [proof guide](Addenda264-266/PROOFS.md) identifies the analytic arguments supplied in the manuscripts.

## Addendum 263 · Geometry Before Observation

[Canon paper](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-263-geometry-before-observation.md) · [Lean project](Addendum263/README.md) · [Six figures](Addendum263/addenda/figures/Addendum263) · [Proof guide](Addendum263/PROOFS.md) · [Finite theorem index](Addendum263/THEOREMS.md) · [Analysis index](Addendum263/Analysis/THEOREMS.md)

Six arrangements realize the same macrostate. The illustrated addendum follows them from a multiplicity count to a clocked exchange, then compares the result with a phase-sensitive detector record. The two Lean 4.19.0 projects verify **112 named theorems and supporting lemmas**, including the binomial area limit, the finite grid counts, the Markov probabilities and the interference identity.

[64 finite results](Addendum263/verification/verification.txt) · [48 analytic results](Addendum263/Analysis/verification/verification.txt) · [Independent checks](Addendum263/verification/record.txt) · [Checksums](Addendum263/SHA256SUMS)

## Addendum 262 · Two States Within Two States

[Canon paper](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-262-two-states-within-two-states.md) · [Lean project](Addendum262/README.md) · [Counting changes](Addendum262/R2D/Trace.lean) · [Myosin and muscle](Addendum262/R2D/Muscle.lean) · [Observation windows](Addendum262/R2D/Windows.lean) · [Proof guide](Addendum262/PROOFS.md) · [Theorem index](Addendum262/THEOREMS.md)

Josh Baker describes how his muscle experiments led him to R²D. The worked example follows one myosin head through three attachments and detachments during one sustained contraction. Lean checks six changes of binding state and zero changes of muscle condition. It also shows why a rule that reads only the head sequence cannot recover the muscle count when two allowed records have the same head sequence and different muscle counts.

The December 31, 2026 project [checks 26 named theorems and supporting lemmas](Addendum262/verification/verification.txt) in Lean 4.19.0. [Axiom audit](Addendum262/verification/axioms.txt) · [Record and figure checks](Addendum262/verification/record.txt) · [Checksums](Addendum262/SHA256SUMS)

## Addendum 261 · What Are You Counting?

[Canon paper](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-261-what-are-you-counting.md) · [Lean project](Addendum261/README.md) · [Counting the circles](Addendum261/R2D/Figure.lean) · [Muscle states](Addendum261/R2D/Muscle.lean) · [Hill’s equation](Addendum261/R2D/Hill.lean) · [Proof guide](Addendum261/PROOFS.md) · [Theorem index](Addendum261/THEOREMS.md)

This educational addendum applies the canon’s counting rule to a diagram in which one red circle counts once inside the blue boundary and encloses three green circles of its own. It then compares myosin mechanochemistry with A. V. Hill’s description of muscle. The Lean proofs check the nested counts, the consequences of the reported myosin populations and the algebra of Hill’s equation under the stated calibration.

The December 31, 2026 project [checks 45 named theorems and supporting lemmas](Addendum261/verification/verification.txt) in Lean 4.19.0. [Axiom audit](Addendum261/verification/axioms.txt) · [Figure checks](Addendum261/verification/figure.txt) · [Checksums](Addendum261/SHA256SUMS)

## Addendum 260 · What Are the Ones Beneath One Bit?

[Canon paper](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-260-what-are-the-ones-beneath-one-bit.md) · [Lean project](Addendum260/README.md) · [Main results](Addendum260/R2D/MainResult.lean) · [Proof guide](Addendum260/PROOFS.md) · [Theorem index](Addendum260/THEOREMS.md)

A myosin head can remain detached while its relay helix changes shape. Which replacements count as preserving one answer? Two exhaustive, separated classes of replacements determine the bit up to reversal. The class sizes alone leave the pairing open. A projection from complete records recovers the earlier answers once the questions have been specified.

The December 31, 2026 project [checks 82 named theorems and supporting lemmas](Addendum260/verification/verification.txt) in Lean 4.19.0. [Axiom audit](Addendum260/verification/axioms.txt) · [Independent checks](Addendum260/verification/examples.txt) · [Checksums](Addendum260/SHA256SUMS)

## Addendum 259 · From Boltzmann to the Absolute Shtuka

[Canon paper](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-259-from-boltzmann-to-the-absolute-shtuka.md) · [Illustrated PDF](Addendum259/R2D-Addendum-259.pdf) · [Lean project](Addendum259/README.md) · [Main results](Addendum259/R2D/MainResult.lean) · [Proof guide](Addendum259/PROOFS.md) · [Theorem index](Addendum259/THEOREMS.md)

A two-switch update and Frobenius at 7 act alike on four positions. Two different readings give the same complete signal from A and the same distribution of records under uniform sampling. Under the stated chart laws, single exchanges recover which positions count together. The comparison concerns the finite reference used in the proposed absolute shtuka.

The December 30, 2026 project [checks 150 named theorems and supporting lemmas](Addendum259/verification/verification.txt) in Lean 4.19.0. [Axiom audit](Addendum259/verification/axioms.txt) · [Independent checks](Addendum259/verification/examples.txt) · [Checksums](Addendum259/SHA256SUMS)

## Addenda 251–258 · Enclosing multiplicity and the absolute shtuka

[Collected papers](Addenda251-258/R2D-Addenda-251-258.pdf) · [Lean project](Addenda251-258/README.md) · [Proof guide](Addenda251-258/PROOFS.md) · [Theorem index](Addenda251-258/THEOREMS.md) · [Axiom audit](Addenda251-258/verification/axioms.txt) · [Checksums](Addenda251-258/SHA256SUMS)

The eight papers of December 30, 2026 ask what arithmetic preserves about an enclosing classification. At an interior depth, under the stated chart and support hypotheses, exchanging two positions fixes the finite reference flag exactly when the positions belong to the same class.

| Canon paper | Lean source | PDF | Theorems and lemmas |
|---|---|---|---:|
| [251 · What Must Langlands Preserve?](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-251-what-must-langlands-preserve.md) | [Lean](Addenda251-258/R2D/Addendum251.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-251.pdf) | 28 |
| [252 · How Much Arithmetic Does Enclosure Determine?](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-252-how-much-arithmetic-does-enclosure-determine.md) | [Lean](Addenda251-258/R2D/Addendum252.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-252.pdf) | 22 |
| [253 · The Geometry of Compatible Replacements](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-253-the-geometry-of-compatible-replacements.md) | [Lean](Addenda251-258/R2D/Addendum253.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-253.pdf) | 24 |
| [254 · The Arithmetic Cost of a Geometric Distinction](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-254-the-arithmetic-cost-of-a-geometric-distinction.md) | [Lean](Addenda251-258/R2D/Addendum254.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-254.pdf) | 22 |
| [255 · What Does Arithmetic Height Count?](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-255-what-does-arithmetic-height-count.md) | [Lean](Addenda251-258/R2D/Addendum255.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-255.pdf) | 30 |
| [256 · What Forces Equal Replacement Intervals?](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-256-what-forces-equal-replacement-intervals.md) | [Lean](Addenda251-258/R2D/Addendum256.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-256.pdf) | 28 |
| [257 · The Enclosing Origin of the Arithmetic Reference](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-257-the-enclosing-origin-of-the-arithmetic-reference.md) | [Lean](Addenda251-258/R2D/Addendum257.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-257.pdf) | 18 |
| [258 · Enclosing Multiplicity and the Absolute Shtuka](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-258-enclosing-multiplicity-and-the-absolute-shtuka.md) | [Lean](Addenda251-258/R2D/Addendum258.lean) | [PDF](Addenda251-258/pdf/R2D-Addendum-258.pdf) | 34 |

The shared project [checks 206 named theorems and supporting lemmas](Addenda251-258/verification/verification.txt) in Lean 4.19.0. The [finite examples](Addenda251-258/verification/examples.txt) give independent calculations. The guide identifies the analytic and arithmetic arguments supplied in the papers and the assumptions on the proposed absolute shtuka.

## Addendum 250 · The Enclosing Origin of Higher-Dimensional Arithmetic Representations

[Lean project](Addendum250/README.md) · [Proof guide](Addendum250/PROOFS.md) · [Theorem index](Addendum250/THEOREMS.md) · [Axiom audit](Addendum250/records/axioms.txt) · [Checksums](Addendum250/SHA256SUMS)

**[250 · The Enclosing Origin of Higher-Dimensional Arithmetic Representations](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-250-the-enclosing-origin-of-higher-dimensional-arithmetic-representations.md)** · [PDF](Addendum250/R2D-Addendum-250.pdf) · December 30, 2026

A faithful linear action of the full group preserving a partition into $m$ independently reversible pairs requires exactly $m$ dimensions over the complex numbers. For the roots of $x^4=2$, the determinant recovers the sign in Addendum 248. The trace counts the fixed roots minus the fixed pairs.

The 153 public Lean declarations include the dimension bound, the two coefficients in the quartic model and the finite versus global comparison under explicit arithmetic assumptions. [Three independent calculations](Addendum250/records/numerics.txt) agree at 52,372 odd indices, including the first 10,000 odd primes.

## Addenda 248–249 · Arithmetic reciprocity and reversible distinctions

[Lean project](Addenda248-249/README.md) · [Proof guide](Addenda248-249/PROOFS.md) · [Theorem index](Addenda248-249/THEOREMS.md) · [Axiom audit](Addenda248-249/records/axioms.txt) · [Checksums](Addenda248-249/SHA256SUMS)

**[248 · Arithmetic Reciprocity Before Numerical Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-248-arithmetic-reciprocity-before-numerical-multiplicity.md)** · [PDF](Addenda248-249/R2D-Addendum-248.pdf) · December 30, 2026

When every allowed transition admits all representatives of the two classes, changing how many ways each class can be realized preserves the common reversible readings. A distinguishable inverse with the same square as its replacement gives a four-position cycle and the arithmetic character modulo four.

**[249 · Irreversible Enclosure and Reversible Arithmetic](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-249-irreversible-enclosure-and-reversible-arithmetic.md)** · [PDF](Addenda248-249/R2D-Addendum-249.pdf) · December 30, 2026

A load can remain displaced after a molecular switch returns. The paper gives an exact test for a reversible four-position update on a retained distinction. The two papers share 151 public Lean declarations, including supporting lemmas. A [separate enumeration](Addenda248-249/records/partitions.txt) tests all 4,140 partitions of the eight-case example.

## Addendum 247 · Arithmetic Reciprocity and the Compatibility of Addition and Multiplication

[Lean project](Addendum247/README.md) · [Proof guide](Addendum247/PROOFS.md) · [Theorem index](Addendum247/THEOREMS.md) · [Core audit](Addendum247/verification/core-axioms.txt) · [Mathlib audit](Addendum247/verification/mathlib-axioms.txt) · [Checksums](Addendum247/SHA256SUMS)

**[Read Addendum 247 in the canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-247-arithmetic-reciprocity-and-the-compatibility-of-addition-and-multiplication.md)** · [Eight-page PDF](Addendum247/R2D-Addendum-247-Arithmetic-Reciprocity.pdf) · December 29, 2026

The parities of the counts for selecting one and two motors give the values of a sine wave at every integer. The general result identifies which finite records of selection multiplicities determine a Dirichlet character. The same least period specifies the additive continuations and the corresponding cyclotomic Galois character.

The 147 named theorems include 119 in the standalone Lean project and 28 in the Mathlib supplement. They also verify a prime rule that agrees with some character on every finite sample, although no single character agrees globally.

## Addenda 245–246 · The absolute shtuka and the limits of mathematical unification

[Lean project](Addenda245-246/README.md) · [Proof guide](Addenda245-246/PROOFS.md) · [Theorem index](Addenda245-246/THEOREMS.md) · [Axiom audit](Addenda245-246/verification/axioms.txt) · [Verification record](Addenda245-246/verification/clean-run.txt) · [Independent checks](Addenda245-246/verification/examples.txt) · [Checksums](Addenda245-246/SHA256SUMS)

**[245 · The Absolute Shtuka and the Arithmetic of Recursive Replacement](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-245-the-absolute-shtuka-and-the-arithmetic-of-recursive-replacement.md)**
The binomial coefficients that count motor arrangements also give the prime-field selection identities. A specified completion rule counts each finished block once. The invariance of a reading alone leaves the arithmetic action undetermined.

**[246 · The Universality of Enclosure and the Limits of Mathematical Unification](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-246-the-universality-of-enclosure-and-the-limits-of-mathematical-unification.md)**
A finite family of prime comparisons determines the count modulo the least common multiple of its cutoffs. A complete record determines whether an enclosure is final exactly when all admissible cases giving that record agree on finality.

The project includes 62 named theorems for 245 and 63 for 246. The guide separates the local proofs from the external arithmetic construction and the interpretation of the muscle measurements.

## Addenda 243–244 · Enclosing multiplicity

[Lean project](Addenda243-244/README.md) · [Proof guide](Addenda243-244/PROOFS.md) · [Theorem index](Addenda243-244/THEOREMS.md) · [Axiom audit](Addenda243-244/verification/axioms.txt) · [Verification record](Addenda243-244/verification/clean-run.txt) · [Independent checks](Addenda243-244/verification/examples.txt) · [Checksums](Addenda243-244/SHA256SUMS)

**[243 · Enclosing Multiplicity in Quantum Gravity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-243-enclosing-multiplicity-in-quantum-gravity.md)**
A complete table of positive cycle counts can leave the number of primary states unresolved. A clock measuring quantum periods recovers gravitational recurrence precisely when the observer can also establish the occurrences per period against a readable local count.

**[244 · The Ontological Priority of Enclosing Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-244-the-ontological-priority-of-enclosing-multiplicity.md)**
Two classifications yield the same local counts and the same observed alternation for all time. With the allowed extensions held fixed, the direction of enclosing possibility reverses. One substitution distinguishes the classifications.

The project includes 102 named theorems for 243, 33 for 244 and 22 from 241. The guide identifies the external modular results and the orbit enumeration hypothesis.

## Addendum 242 · The Incompatibility of Quantum and Gravitational Readability

[Canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md) · [Lean project](Addendum242/README.md) · [Proof guide](Addendum242/PROOFS.md) · [Theorem index](Addendum242/THEOREMS.md) · [Axiom audit](Addendum242/verification/axioms.txt) · [Verification record](Addendum242/verification/clean-run.txt) · [Independent checks](Addendum242/verification/examples.txt)

Suppose two quantum energy spacings count enclosing and local cycles under one calibration. If both measurements span the same number of occupation steps, their ratio recovers the directed recurrence even when the observer never sees an enclosing return. A gravitational readability horizon excludes that joint reading for the same observer.

Six modules contain 67 named theorems for Addendum 242. Two unchanged modules supply 34 theorems from Addendum 241.

## Addenda 239–241 · Gravitational Area and the Unreadability of Its Recurrence

[Open the shared Lean project](Addenda239-241/README.md) · [Proof guide](Addenda239-241/PROOFS.md) · [Theorem index](Addenda239-241/THEOREMS.md) · [Axiom audit](Addenda239-241/verification/axioms.txt) · [Verification record](Addenda239-241/verification/clean-run.txt) · [Independent checks](Addenda239-241/verification/examples.txt)

**[239 · Continuous Gravitational Geometry from Discrete Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-239-continuous-gravitational-geometry-from-discrete-multiplicity.md)**  
Admitting all pairs at a new threshold changes a whole count. In the limiting family of Addendum 208, adjacent ratios can approach one from above, and a doubling can be divided into arbitrarily many equal logarithmic increments.

**[240 · The Distinction That Gravitational Quantization Must Preserve](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-240-the-distinction-that-gravitational-quantization-must-preserve.md)**  
The same local choices can supply either ordered histories or their totals. At fixed branching, the receiving multiplicity repeats a common factor exactly when the mean number of continuation pairs identified as one stays the same.

**[241 · Gravitational Area and the Unreadability of Its Recurrence](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md)**  
Four local closures and a fourfold change in multiplicity can accompany one enclosing occurrence or two. Both passages admit every final realization. One observation at the second closure distinguishes them.

Under the stated replacement law, with fixed branching, a readable local tally and a readable nonzero area change, the directed recurrence is recoverable exactly when the geometric mean of the identification multiplicities is recoverable.

The seven modules contain 130 named theorems.

## Addendum 238 · Three Modes and the Pauli Principle

[Canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-238-three-modes-and-the-pauli-principle.md) · [Lean project](Addendum238/README.md) · [Proof map](Addendum238/PROOFS.md) · [77 named theorems](Addendum238/verification/theorems.csv) · [Axiom audit](Addendum238/verification/axioms.txt) · [Verification record](Addendum238/verification/run.txt) · [Independent checks](Addendum238/verification/checks.txt)

Two orders of transfer give the same three spatial occupations and leave different pairs in a spin singlet. Under separate composition and the common transfer identities, the only finite positive capacity of a complete mode is one. Unlimited repetition also satisfies the identities. A nonzero same-orbital singlet selects the binary law for electrons.

## Addenda 236–237 · The Form of an Atomic Orbital

**[236 · The Angular Form of an Atomic Orbital](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-236-the-angular-form-of-an-atomic-orbital.md)**

A zero of one axial contribution at the magic angle allows the crystal doublet to retain up to one third of the total weight. Opposite signed occupancy differences give a normalized angular partition for every order before the cap fraction is assigned an angle.

[Lean project](Addendum236/README.md) · [Proof map](Addendum236/PROOFS.md) · [68 named theorems](Addendum236/verification/theorems.csv) · [Axiom audit](Addendum236/verification/axioms.txt) · [Verification record](Addendum236/verification/run.txt) · [Independent checks](Addendum236/verification/checks.txt)

**[237 · The Radial Form of an Atomic Orbital](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-237-the-radial-form-of-an-atomic-orbital.md)**

The hydrogenic $2s$ and $2p$ states have different radial nodes and the same reciprocal mean length $4a$. The separate weights, common totals and two-mark comparison determine a common replacement rule. Its incidence counts lead to the inverse-count term and a radial difference equation.

[Lean project](Addendum237/README.md) · [Proof map](Addendum237/PROOFS.md) · [70 named theorems](Addendum237/verification/theorems.csv) · [Axiom audit](Addendum237/verification/axioms.txt) · [Verification record](Addendum237/verification/run.txt) · [Independent checks](Addendum237/verification/checks.txt) · [Radial supplement](Addendum237/text/supplement-237-common-response-and-radial-node.md)

## Addenda 233–235 · Mathematics Before Occupancy

[Open the shared Lean project](Addenda233-235/README.md) · [Proof guide](Addenda233-235/PROOFS.md) · [Theorem index](Addenda233-235/THEOREMS.md) · [Axiom audit](Addenda233-235/verification/axioms.txt) · [Verification record](Addenda233-235/verification/clean-run.txt)

**[233 · Mathematics Before Occupancy](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-233-mathematics-before-occupancy.md)**  
An enclosing comparison determines which alternatives count together before any one of them is occupied. Two enclosures can admit the same occupied history and every adjacent total while assigning opposite signs to a multiplicity difference. A three-place comparison recovers the distinction.

**[234 · Physical Realization Is Constrained by Mathematical Compatibility](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-234-physical-realization-is-constrained-by-mathematical-compatibility.md)**  
Any sufficient physical state must distinguish two preparations if the same subsequent test requires different responses. In the three-place model the minimum is one, three, four or twelve states, according to which endings the enclosure must recognize.

**[235 · Prime Recurrence and the Elementary Multiplicity of Replacement](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-235-prime-recurrence-and-the-elementary-multiplicity-of-replacement.md)**  
The displacement of hidden changes identifies the compatible extensions of a joint recurrence. At a prime power the smallest nonconstant classification stable under common addition and rotation has $p$ classes. Requiring completion through $r$ successive differences needs exactly $p^r$ states when every hidden ending is permitted.

The nine modules contain 250 named theorems. The shared module proves that an undersized record must merge two beginnings that a permitted ending distinguishes.

## Addendum 232 · What Must a Fixed Area Distinguish?

[Open the Lean project](Addendum232/README.md) · [Proof guide](Addendum232/PROOFS.md) · [Theorem index](Addendum232/verification/theorems.csv) · [Verification record](Addendum232/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-232-what-must-a-fixed-area-distinguish.md)

In the restricted renewal of Addendum 231, four fixed marks and the current label suffice for every subsequent report even as the background doubles. Requiring complementary completion of an opening of length $m$ distinguishes $2^m$ beginnings with the same background history.

The five modules contain 68 named theorems. Independent checks cover 32,193 future reports and 349,525 completion tests.

## Addendum 231 · When Must the Background Increase?

[Open the Lean project](Addendum231/README.md) · [Proof guide](Addendum231/PROOFS.md) · [Theorem index](Addendum231/verification/theorems.csv) · [Verification record](Addendum231/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-231-when-must-the-background-increase.md)

A positive increment is necessary when every successful permitted uniform reading has fewer labels than the first reading. If nondecreasing steps can be freely composed along the indicated paths, sustained necessity in a finite comparison is equivalent to the absence of a reachable cycle of unit steps.

The 4 modules contain 60 named theorems. The independent enumeration tests 74,954 permitted-pair tables through four rows and four columns. The five projects for Addenda 227–231 contain 315 distinct public theorems in 23 modules.

## Addendum 230 · What Survives the Same Background Increase?

[Open the Lean project](Addendum230/README.md) · [Proof guide](Addendum230/PROOFS.md) · [Theorem index](Addendum230/verification/theorems.csv) · [Verification record](Addendum230/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-230-what-survives-the-same-background-increase.md)

The occupied positions of a joint table determine which answers remain readable in both classifications. Five four-switch comparisons give the same ratio of 9/4 and attain every possible maximum from one through four common answers.

The 3 modules contain 45 named theorems. The checks include 3,042 comparisons of answer profiles and initial group sizes. Identifying the ratio with a realized loss requires the additional correspondence specified in the manuscript.

## Addendum 229 · Does the Background Count the Returns?

[Open the Lean project](Addendum229/README.md) · [Proof guide](Addendum229/PROOFS.md) · [Theorem index](Addendum229/verification/theorems.csv) · [Verification record](Addendum229/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-229-does-the-background-count-the-returns.md)

At eight switches, a background count of 20 can reach 80 in either two or three returns. In the specified family of split comparisons, eight is the smallest fixed ensemble permitting equal products with different tallies.

The 7 modules contain 89 named theorems. The calculation checks 8,191 mixtures of the two complete passages and 349,524 arrangements for the completion test. The physical interpretation of the return unit is specified separately.

## Addendum 228 · What Must a Return Renew?

[Open the Lean project](Addendum228/README.md) · [Proof guide](Addendum228/PROOFS.md) · [Theorem index](Addendum228/verification/theorems.csv) · [Verification record](Addendum228/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-228-what-must-a-return-renew.md)

When the same factor carries every viable count into a viable count at the next cut, the count in units of the minimum required for continuation cannot decrease. A repeatable five-switch pattern can still contain a decreasing step.

The 6 modules contain 91 named theorems. The distinction between a positive lower bound and an indivisible unit is tested on 3,969 two-type systems. The switch checks cover 4,094 assignments of orientation.

## Addendum 227 · Which End of a Passage Is Later?

[Open the Lean project](Addendum227/README.md) · [Proof guide](Addendum227/PROOFS.md) · [Theorem index](Addendum227/verification/theorems.csv) · [Verification record](Addendum227/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-227-which-end-of-a-passage-is-later.md)

Simultaneous reversal preserves the comparisons of Addendum 226. Under Postulate 5, a whole background count required at an intermediate cut can distinguish two chronologies even when both give whole counts at the endpoints.

The 3 modules contain 30 named theorems. The order test uses the directional assignment of the Second Law. Independent checks cover 228,528 comparisons of two consecutive segments.

## Addendum 226 · What Makes a Correspondence Spatial or Temporal?

[Open the Lean project](Addendum226/README.md) · [Proof guide](Addendum226/PROOFS.md) · [Theorem index](Addendum226/verification/theorems.csv) · [Verification record](Addendum226/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-226-what-makes-a-correspondence-spatial-or-temporal.md)

The enclosing multiplicity determines which changes can serve as references for one another. In the complete integer comparison, two shell readings of distinct directions give a positive squared interval when counted jointly and a negative squared interval when compared by difference.

The 9 modules contain 167 named theorems. The manuscript identifies the additional calibration required to interpret the count as a spatial separation or an elapsed reading. The seven projects together contain 732 distinct named declarations, including six private helpers, after counting the shared Mirror module once.

## Addendum 225 · What Counts the Returns?

[Open the Lean project](Addendum225/README.md) · [Proof guide](Addendum225/PROOFS.md) · [Theorem index](Addendum225/verification/theorems.csv) · [Verification record](Addendum225/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-225-what-counts-the-returns.md)

A boundary can recognize a completed return after losing its tally. Exact counting requires every history with the same retained answer to contain the same number of returns. For an indefinitely repeatable unit, a stable record is exact or eventually periodic.

The 9 modules contain 133 named theorems. The project shares the 23 exchange results in the Mirror module with Addendum 224. The manuscript distinguishes a relative calibration from an additive tally of returns.

## Addendum 224 · What Makes a Return a Clock?

[Open the Lean project](Addendum224/README.md) · [Proof guide](Addendum224/PROOFS.md) · [Theorem index](Addendum224/verification/theorems.csv) · [Verification record](Addendum224/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-224-what-makes-a-return-a-clock.md)

Two recurrence classes admit a common calibration when all matched counts are positive multiples of a single coprime pair. Exchanging directed readings forces reciprocal factors when the comparison distinguishes the balanced counts used in the exchange.

The 6 modules contain 101 named theorems. The manuscript treats the approach to balance when the available reference changes are dense, and gives a counterexample for a restricted set of changes.

## Addendum 223 · What Is Duration?

[Open the Lean project](Addendum223/README.md) · [Proof guide](Addendum223/PROOFS.md) · [Theorem index](Addendum223/verification/theorems.csv) · [Verification record](Addendum223/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-223-what-is-duration.md)

Two passages can share the same endpoint counts and differ in elapsed duration. Pairing the opposed increments within each uniform segment determines which contributions accumulate along the passage.

The 6 modules contain 98 named theorems. The manuscript treats the integral for accumulated duration and the real sampling bounds. The verification retains the finite arithmetic assumptions at each comparison.

## Addendum 222 · What Is Depth?

[Open the Lean project](Addendum222/README.md) · [Proof guide](Addendum222/PROOFS.md) · [Theorem index](Addendum222/verification/theorems.csv) · [Verification record](Addendum222/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-222-what-is-depth.md)

A projection can retain the separate counts of an occupied form while losing their correspondence. In the balanced catalogue the number of compatible divisions determines the magnitude of the missing coordinate. An oriented comparison determines its sign.

The 8 modules contain 117 named theorems. The finite checks include 714 scenes on a nine-pair grid. The area limit and the calibration of a physical viewpoint are developed in the manuscript.

## Addendum 221 · Why Three Dimensions?

[Open the Lean project](Addendum221/README.md) · [Proof guide](Addendum221/PROOFS.md) · [Theorem index](Addendum221/verification/theorems.csv) · [Verification record](Addendum221/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-221-why-three-dimensions.md)

A change of correspondence can preserve every separately reported total. In the minimum binary comparison, two independent margins and one change at fixed margins give three independent distinctions. The enclosing count of compatible divisions supplies their geometry.

The 6 modules contain 79 public theorems and one private helper. Finite enumeration covers all 65,808 nonempty binary catalogues on one through four questions. The rank argument and limiting geometry are developed in the manuscript.

## Addendum 220 · Why Three?

[Open the Lean project](Addendum220/README.md) · [Proof guide](Addendum220/PROOFS.md) · [Theorem index](Addendum220/verification/theorems.csv) · [Verification record](Addendum220/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-220-why-three.md)

Two classifications allow at most three kinds of change between distinct joint answers. The smallest exchange preserving each alternative’s number of partners acts on four alternatives. When both endpoints remain readable without order, the three contributions attain the magic angle together.

The 7 modules contain 54 public theorems and five private helpers. The independent enumeration covers pairs of partitions on two through eight alternatives. The text develops the geometric interpretation and the orbital application.

## Addendum 219 · What Does the Magic Angle Count?

[Open the Lean project](Addendum219/README.md) · [Proof guide](Addendum219/PROOFS.md) · [Theorem index](Addendum219/verification/theorems.csv) · [Verification record](Addendum219/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-219-what-does-the-magic-angle-count.md)

A single catalogue supplies the label counts for each part and for the whole. Three parts attain the magic angle together precisely when they share no readable labels and have equal numbers of internal agreements. With cyclic replacement, the second Legendre polynomial gives the ratio of cross-part agreement to internal agreement.

Eight Lean modules contain 90 public theorems and five private helpers. The [cyclic examples](Addendum219/verification/cyclic.csv) keep all marginal totals fixed. The [directional contrasts](Addendum219/verification/contrast.csv) and [lunar comparison](Addendum219/verification/tides.csv) distinguish a single angular zero from the other balance conditions.

## Addendum 218 · When the Moon Returns

[Open the Lean project](Addendum218/README.md) · [Proof guide](Addendum218/PROOFS.md) · [Theorem index](Addendum218/verification/theorems.csv) · [Verification record](Addendum218/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-218-when-the-moon-returns.md)

Two ways of changing an orbit recover the normalized area of Addendum 215 under a common tidal calibration. Recession, change in eccentricity and slowing of Earth together leave one pairing undetermined among four tidal constituents. Total dissipation preserves the ambiguity. An independent reading of the selected semidiurnal or diurnal contribution resolves it in this model.

Six Lean modules contain 50 named theorems. The [worked example](Addendum218/verification/exchange.csv) keeps the three rates and total dissipated power fixed while exchanging contributions between the two tidal orders.

## Addendum 217 · What Must Different Intelligences Agree Upon?

[Open the Lean project](Addendum217/README.md) · [Proof guide](Addendum217/PROOFS.md) · [Theorem index](Addendum217/verification/theorems.csv) · [Verification record](Addendum217/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-217-what-must-different-intelligences-agree-upon.md)

Two observers may have no varying answer that each can give independently and still be able to identify every assignment together. If each distinguishes 100 classes and the common classification has one class, every joint count from 199 to 10,000 is attainable.

The eight Lean modules contain 64 public theorem declarations and 39 private helpers. They also establish the one-versus-99 calibration result for two dials with 100 positions each and prove that a change of query and key coordinates can preserve every attention score. The manuscript proposes a human–AI collaboration test and gives the rationale for the R²D Critical Evaluation Project.

## Addendum 216 · Who Is Taking the Turing Test?

[Open the Lean project](Addendum216/README.md) · [Proof guide](Addendum216/PROOFS.md) · [Theorem index](Addendum216/verification/theorems.csv) · [Verification record](Addendum216/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-216-who-is-taking-the-turing-test.md)

An observer can choose the next question from the entire record of earlier answers. For the 232-place experiment in Addendum 214, the first decisive question must hold 117 returns in place together. Changing the comparison to equal totals versus pairing gives a threshold of 16 on a row of 30.

In the twelve-place experiment one question can separate two proposed rules. Certifying pairing against every allowed alternative takes [426 readings](Addendum216/verification/questions.csv). The eight new Lean modules contain 40 public theorem declarations and 15 private helpers. The project includes the counting argument, independent enumeration and [AI pilot record](Addendum216/experiment/README.md).

## Addendum 215 · The Form of an Orbit

[Open the Lean project](Addendum215/README.md) · [Proof index](Addendum215/PROOFS.md) · [Verification record](Addendum215/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md)

Four sampled clock weights give $32/41$ on an ellipse with axis ratio $4/5$. The manuscript derives the difference between samples and integrated intervals. It then recovers normalized area and relative radius from timing and direction at the focus.

The seven Lean modules contain 68 public theorem declarations and 17 private helpers. They give a criterion for recovering integer phase counts and exhibit two clocks with the same overall fraction of agreement. The return counterexample shows why a complete ordinary orbital record can leave the enclosing count unresolved.

## Addendum 214 · What Must Occur Together?

[Open the Lean project](Addendum214/README.md) · [Proof index](Addendum214/PROOFS.md) · [Verification record](Addendum214/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md)

The same 464 marked beginnings and ends admit 465 different occurrence distributions. Requiring complementary pairs fixes the distribution while leaving every choice at any 116 of the 232 variable places available. At 117 places, some choices have no paired completion.

The nine modules contain 85 named theorems and supporting lemmas. Lean also checks two converse examples. Even equal occurrence counts for all four joint states can leave the returns impossible to pair. The pairing in muscle remains a proposed physical condition.

## Addendum 213 · The Form of Muscle

[Open the Lean project](Addendum213/README.md) · [Proof index](Addendum213/PROOFS.md) · [Verification record](Addendum213/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md)

Two of four myosin heads are attached. One assignment preserves their identities, four give one attachment in each pair and six preserve the total. Which of these changes preserves the form of muscle?

The 10 modules contain 128 named theorems and supporting lemmas. All 24 regression examples passed. Lean checks the paired counts, the finite bounds on π, recovery of the binary bias up to exchange and the semicircle limit. The prediction for Hill’s shortening-heat coefficient requires explicit mechanical assumptions.

## Addendum 212 · Mercury Between Perihelia

[Open the Lean project](Addendum212/README.md) · [Proof index](Addendum212/PROOFS.md) · [Verification record](Addendum212/verification/run.txt) · [Numerical companion](Addendum212/numerics/README.md) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-212-mercury-between-perihelia.md)

Which radial calibrations can still be distinguished after fitting the orbit? The same angular return can occupy different numbers of clock marks. A separate count compares each passage with its reference. A pooled count permits an improvement on one passage to offset a loss on another.

The 12 modules contain 130 named theorems and supporting lemmas. All 39 regression examples passed. Lean establishes the counts of one and two under the reported rounding bounds. The separate range calculations use the reduced MESSENGER observations.

## Addendum 211 · Retained Closure and the Readability of Consciousness

[Open the Lean project](Addendum211/README.md) · [Proof index](Addendum211/PROOFS.md) · [Verification record](Addendum211/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-211-retained-closure-and-the-readability-of-consciousness.md)

Whose experience guides the next act? At four crossings, sixteen response tables agree on every ordinary and reference reading. Under the record actually present, the forecast can matter at zero, one, two or three crossings. Moving a predictive controller from a quadrotor to a ground station can also preserve every flight record.

The 13 Lean modules contain 126 named theorems and supporting lemmas. All 38 regression examples passed. The proofs distinguish what an enclosing comparison preserves from what an observer can determine. The manuscript specifies the physical premises for attributing functional consciousness and leaves sentience open.

## Addendum 210 · What Closes at Perihelion?

[Open the Lean project](Addendum210/README.md) · [Proof index](Addendum210/PROOFS.md) · [Verification record](Addendum210/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-210-what-closes-at-perihelion.md)

Mercury returns to its least separation from the Sun. How far has that direction turned? The common reversal of the Hopf marks leaves the direction unchanged. Under the static comparison of Addendum 208, the leading advance depends on how the compatible extension count changes from one shell to another at twice its radius. Reciprocal calibration gives 42.98 arcseconds per Julian century for the nominal Mercury inputs.

At a fixed scale, the profiles of Theorem 210.14 give identical advances. One angle swept from perihelion to the outward crossing of the harmonic mean of the turning radii separates them. The calculated difference at Mercury is 1.10 milliarcseconds per unit change in the profile parameter. It reverses on the inward passage and vanishes at the next perihelion.

The 20 Lean modules contain 196 named theorems and supporting lemmas. All 56 regression examples passed. The [crossing integral](Addendum210/R2D210/Crossing.lean), [counts and angular resolution](Addendum210/R2D210/Marked.lean) and [Mercury bounds](Addendum210/R2D210/CrossingMercury.lean) extend the return, two-shell and profile recovery results.

## Addendum 209 · Recursive Orbital Replacement and the Hopf Fibration

[Open the Lean project](Addendum209/README.md) · [Proof index](Addendum209/PROOFS.md) · [Verification record](Addendum209/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md)

What returns after one orbit? Reversing one recurrence mark changes the opening count from four to sixteen. Reversing both preserves the entire position record. A new partner can distinguish the two presentations of the same marked orbit. The addendum determines when each mark must survive separately and relates that requirement to the Hopf fibration across the completed planar family.

The 11 Lean modules contain 141 named theorems and supporting lemmas. All 32 regression examples passed. Lean checks the counts, sampling bounds, Hopf fibers, chart changes, winding equation for lifted transitions and continuous transport. The manuscript gives the global gluing argument and the physical interpretation of the receiving measure.

## Addendum 208 · Multiplicity Before Gravitational Area

[Open the Lean project](Addendum208/README.md) · [Proof index](Addendum208/PROOFS.md) · [Verification record](Addendum208/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md)

When does the shell count also measure gravitational support? One calibration works across shells exactly when retaining the surrounding record leaves the same mean fraction of labels available at every shell. Two six-shell catalogs agree on all counts involving up to three labels, yet only one admits this calibration.

The 15 Lean modules contain 194 named theorems and supporting lemmas. All 28 regression examples passed. The shell and projection limits use explicit lattice-count estimates. The static comparison states the clock and support assumptions separately.

## Addendum 207 · Occupancy Before Observation

[Open the Lean project](Addendum207/README.md) · [Proof index](Addendum207/PROOFS.md) · [Verification record](Addendum207/verification/run.txt) · [Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md)

Which joint readings survive recursive replacement? Two catalogs of three orbits can agree on every pair count and on the mean area while sharing no triangle area. The proofs give an exact recovery test, sharp error bounds and the attainable parity and reversal means for odd and even numbers of peers. The audit covers 160 named theorems and supporting lemmas in 13 modules, including four adaptations of Addendum 206. All 22 regression examples passed.

## Addendum 206 · π Before Geometry

[Open the Lean project](Addendum206/README.md) · [Proof index](Addendum206/PROOFS.md) · [Verification record](Addendum206/verification/run.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html)

Two independent binary comparisons give nested bounds with a common limit of π. A mixed reversal test determines the quadratic count up to parity. For two bounded contrasts, a nonidentity reversible exchange that preserves pooling and fixes a two-to-one mixture selects the disk under the stated symmetries. Theorem 206.7 equates its area with the binary limit. The audit covers 113 named theorems and supporting lemmas across ten modules. Ten additional regression examples passed.

## Addendum 205 · Recursive Replacement Before Arithmetic Cancellation

[Open the Lean project](Addendum205/README.md) · [Theorem index](Addendum205/Index.md) · [Verification record](Addendum205/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-205-recursive-replacement-before-arithmetic-cancellation.html)

Nine finite counting theorem groups, 44 named theorems and 18 checked examples. The project establishes exact signed divisor and incidence neutrality, the restricted carry recursion and prime transport, quotient closure and the sharp concentration obstruction, and the exact quotient inverse and response criterion. The asymptotic discussion is separate: the RH-equivalent amplitude bound remains unresolved. Independent checks verify 6,000 restricted divisor identities, 27,642 prime transport relationships and the ten-million-boundary carry on 6,323 quotient states.

## Addendum 204 · When Can the Ones Be Replaced Separately?

[Open the Lean project](Addendum204/README.md) · [Proof index](Addendum204/PROOFS.md) · [Verification record](Addendum204/verification/run.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-204-when-can-the-ones-be-replaced-separately.html)

A third comparison can separate two readings even when the first two reports coincide. The project proves the four-way equivalence of Theorem 204.4 from the real comparison coordinates, including the dimension, connectedness and orientation arguments. It verifies the other five numbered theorems, the shell counterexample and the effect of folding away the third sign. The audit covers 203 named declarations, including six reused from Addendum 195, with 15 additional regression examples.

## Addendum 203 · Primes Before Arithmetic Entropy

[Open the Lean project](Addendum203/README.md) · [Theorem index](Addendum203/Index.md) · [Verification record](Addendum203/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-203-primes-before-arithmetic-entropy.html)

Five counting theorem groups, 29 named theorems, 12 checked examples and independent finite enumerations. Prime logarithmic atoms coincide with elementary replacement indices in the complete shift-stable cyclic classification lattice; shared and joint counts are governed by GCD and LCM. Extending the joint arithmetic recurrence recovers the von Mangoldt increments and the second Chebyshev function. The cyclic admission model is explicit, and the classical arithmetic identities are not new prime-distribution theorems.

## Addendum 202 · Recursive Replacement Before Gravitational Entropy

[Open the Lean project](Addendum202/README.md) · [Theorem index](Addendum202/Index.md) · [Verification record](Addendum202/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.html)

These five counting theorems distinguish background symmetry, asymptotic suppression of complete-domain continuation defects, and exact receiving neutrality under recursive reclassification. A common admissible continuation supplies full native joint coverage without equal or independent extension multiplicities. The reclassified native logarithmic comparison inherits the receiving-count limit. Lean 4.19.0 checks 18 new named theorems and nine examples; independent checks cover 370,356 compatible cyclic pairs, 63 exact count ratios, 224 joint-domain cases and all 64 two-by-three relations. The Addendum 200 source dependency is included unchanged and is not counted as new theorems. The native domain selection, common section, physical horizon calibration and unit reference remain explicit conditions.

## Addendum 201 · Geometry, Matter, and Motion

[Open the Lean project](Addendum201/README.md) · [Theorem index](Addendum201/Index.md) · [Verification record](Addendum201/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-201-geometry-matter-and-motion.html)

How much can a table of pair counts tell us about occupancy and motion? The five theorems recover a cycle at the sharp compatibility bound, characterize elementary redistributions, show that complete reversal forces circulation, track what survives a change of boundary, and recognize the weighted family from pair counts. Lean 4.19.0 checked 123 public theorem declarations and 17 examples. The physical interpretation of occupancy as matter and the calibration of rulers and clocks remain separate.

## Addendum 200 · What Does the Gravitational Horizon Count?

[Open the Lean project](Addendum200/README.md) · [Theorem index](Addendum200/Index.md) · [Verification record](Addendum200/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-200-what-does-the-gravitational-horizon-count.html)

This development proves the exact elementary and reciprocal binomial multiplicity ratios, common-owner product comparison, normalized logarithmic count limit, reciprocal convergence under sublinear continuation bounds, and the coordinatewise replacement criterion for rectangular compatibility. Lean 4.19.0 and pinned Mathlib checked 28 named theorems and 10 examples with only standard Lean axioms; independent tests cover 1,014 exact integer comparisons and high-resolution counts at two thresholds. The receiving-count limit is inherited from Addenda 198–199. The physical identification of the logarithmic count and its unit reference at the gravitational horizon remain explicit conditions.

## Addendum 199 · What Does π Count in Physics?

[Open the Lean project](Addendum199/README.md) · [Theorem index](Addendum199/Index.md) · [Verification record](Addendum199/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-199-what-does-pi-count-in-physics.html)

This development proves exact projected-label counts, selection of three comparisons under projected redistribution, the quarter and unequal-resolution eighth, Schur-complement and reference-exchange identities, and the calibrated physical coefficient comparisons. The full thermal integral is mechanized via the occupancy series, Gamma moments, summable-integral interchange, and Mathlib's fourth-order zeta result. Lean 4.19.0 and pinned Mathlib checked 57 named theorems and 12 examples with only standard Lean axioms; independent tests cover 75 exact projected-set comparisons and 519 positive-definite quadratic reference comparisons. The continuum measure mappings and the physical horizon log-multiplicity identification retain the scope specified in the manuscript and README.

## Addendum 198 · π Before Radius

[Open the Lean project](Addendum198/README.md) · [Theorem index](Addendum198/Index.md) · [Verification record](Addendum198/Verification.txt) · [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html)

This development counts a symmetric binary landscape before assigning a geometric radius. It formalizes the finite fibers, binomial/Wallis limits, Gamma coefficients, shell derivatives, recursive redistribution, and conditional Keplerian shell–area identities. Lean 4.19.0 and pinned Mathlib checked 54 named theorems and nine examples; only standard Lean axioms occur. The full threshold Riemann-sum convergence and product/layer-measure argument are given in the manuscript. See the README for reproducibility and scope.

## Addendum 197 · What Counts as One Event?

[Lean project](Addendum197/README.md) · [Proof guide](Addendum197/Report.md) · [Theorem index](Addendum197/Index.md) · [Verification record](Addendum197/Verification.txt)

[Addendum 197](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-197-what-counts-as-one-event.html) asks which readings belong to one occurrence and which comparisons can hold together at one reference. With two lists of three marks, the [matching of the middle marks](Addendum197/R2D197/Matching.lean) determines whether two or six strict orders are possible. Every pair can split equally in both cases.

The project proves the [integer cancellation criterion](Addendum197/R2D197/Positive.lean), counts [all orders of the two-list comparison](Addendum197/R2D197/Extensions.lean), and gives an [exact test for exchanging continuations](Addendum197/R2D197/Splicing.lean). The [planar comparison](Addendum197/R2D197/Planar.lean) identifies the same rankings under bounded real projections. A physical clock requires a separate identification.

Lean 4.19.0 and Mathlib v4.19.0 check 115 public theorems and 30 examples.

## Addendum 196 · Enclosing Compatibility Before Computational Construction

[Lean project](Addendum196/README.md) · [Theorem index](Addendum196/Index.md) · [Verification record](Addendum196/Verification.txt)

[Addendum 196](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-196-enclosing-compatibility-before-computational-construction.html) develops the finite replacement criterion into a constructive conditional method. The proofs establish coherent common-rank transport, optimal fiber matching and its deficit, the higher capacity of joint replacement, balance of the constrained native domain, and the obstruction to independent local replacement.

Lean 4.19.0 and Mathlib v4.19.0 checked 24 named theorems with only standard Lean axioms. Independent checks cover 5,608 weighted class allocations, small exhaustive mixed-radix and finite-state domains, and sampled large-domain replacements. The math and tests do not verify the entire algorithm implementation or prove cryptographic security.

## Addendum 195 · What Does the Hopf Fibration Count?

[Lean project](Addendum195/README.md) · [Proof guide](Addendum195/Report.md) · [Theorem index](Addendum195/Index.md) · [Verification record](Addendum195/Verification.txt)

[Addendum 195](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html) asks how many readings can give the same internal comparison when a common reference is covered. In the continuous two-role model the Hopf map forgets that reference. Each fiber contains all common rotations of the occupied marks.

[Theorem 195.4](Addendum195/R2D195/Multiplicity.lean) proves that a record of winding $k$ carries a continuous unordered collection of $r>0$ readings of winding $\ell$ exactly when $k\mid r\ell$. The proof derives the winding equation from the two charts. Every permitted size also admits [distinct readings](Addendum195/R2D195/Distinct.lean). For an exact reference and nonzero $k$, the minimum size is $|k|$.

Lean 4.19.0 and Mathlib v4.19.0 check 68 named results and 26 examples. The proof guide identifies the geometric arguments supplied in the manuscript.

## Addendum 194 · Deniable computation

[Lean project](Addendum194/README.md) · [Theorem index](Addendum194/Index.md) · [Verification record](Addendum194/Verification.txt)

[Addendum 194](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-194-deniable-computation.html) applies enclosing continuation profiles to admissible replacement accounts. The finite Hall criterion, optimal matching deficit, directed replacement capacity, dependent product comparison, and conditional correctness/recovery results are checked in Lean 4.19.0 and Mathlib v4.19.0. All 30 named theorems passed the standard-axiom audit. Independent checks cover all 512 three-by-three compatibility relations, 2,303 chain-size/advance comparisons, and 7,100 common-decoder inequalities. The finite model does not establish cryptographic efficiency, security or the reported Note 129 construction.

## Addendum 193 · Experience is retained closure

[Lean project](Addendum193/README.md) · [Theorem index](Addendum193/Index.md) · [Verification record](Addendum193/Verification.txt) · [Approved alignment record](Addendum193/alignment/Alignment.md)

[Addendum 193](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-193-experience-is-retained-closure.html) distinguishes the retention of closure in a modified multiplicity landscape, the introspective read of that landscape, and recovery of its enclosing source. An exact native fiber-count criterion characterizes when a read merges different retained landscapes. The four-case model gives two retained landscapes and one coarse read, and separates local continuation sufficiency from enclosing reconstruction.

The standalone project contains 57 explicitly named theorems checked locally using Lean 4.19.0 and the bundled standard library. No project-specific axioms or admitted proofs were found; independent enumeration verifies 32,768 count-comparison cases and 256 reconstruction cases. The finite model specifies the comparison protocol and persistence window; the experience postulate and its physical mapping remain distinct from the counts.

## Addendum 192 · When Do Two Rulers Count as One?

[Lean project](Addendum192/README.md) · [Proof guide](Addendum192/Report.md) · [Theorem index](Addendum192/Index.md) · [Verification record](Addendum192/Verification.txt)

[Addendum 192](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-192-when-do-two-rulers-count-as-one.html) asks when two equal lengths can replace one another under a common change. Three realizations suffice to rule out a fixed weight per ordered substitution. Counting the class sizes at which the answers change recovers the logarithmic measure exactly.

The companion verifies the opening lemma, six theorems and two corollaries. Under the balanced comparison, the coefficient is four exactly when equal opposing readings cancel. The identification of the mean score change with gravitational area is explicit in [the final proof](Addendum192/R2D192/Main.lean).

Lean 4.19.0 and Mathlib v4.19.0 check 99 named results, including ten adapted from Addendum 190, and 19 examples. Independent checks cover all 2,905 nested pairs and 14,400 nested triples of partitions on one to six labeled realizations.

## Addendum 191 · Information Does Not Push

[Lean project](Addendum191/README.md) · [Theorem index](Addendum191/Index.md) · [Verification record](Addendum191/Verification.txt)

[Addendum 191](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-191-information-does-not-push.html) proves that reconstruction of enclosing compatibility requires the retained record to distinguish the relevant candidate enclosures. The two parity domains have identical proper partial counts and opposite required completions.

The standalone project contains 33 named theorems checked locally with Lean 4.19.0 and its standard library, with no project-specific axioms. Independent enumeration checks all 6,305 proper patterns in dimension eight. The formal result concerns available comparisons and does not rule out partial functional introspection.

## Addendum 190 · The Common Reference and the Gravitational Factor of Four

[Lean project](Addendum190/README.md) · [Proof guide](Addendum190/Report.md) · [Theorem index](Addendum190/Index.md) · [Verification record](Addendum190/Verification.txt)

[Addendum 190](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) asks when a response can be assigned to One without distinguishing its realizations. If reversing the marks preserves the mean over three equally weighted reference placements, a double mark must score four times as much as a single mark. Agreement at each placement separately also forces equal counts in the tested row.

Lean 4.19.0 checked the opening lemma and five numbered theorems in a project with 102 named results and 18 examples. The [gravitational calculation](Addendum190/R2D190/Bridge.lean) states its physical assumptions explicitly.

## Addendum 189 · Entropy as squared length

[Lean project](Addendum189/README.md) · [Proof guide](Addendum189/Report.md) · [Theorem index](Addendum189/Index.md) · [Verification record](Addendum189/Verification.txt)

[Addendum 189](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-189-entropy-as-squared-length.html) derives the exact distance formula for nested readings under four explicit metric hypotheses. The proof allows unequal class sizes. The same comparison tests also give a family of power representations, so the count alone leaves the exponent open.

Lean 4.19.0 checked 153 named theorems in 19 modules and 14 application examples. The [external model correspondence](Addendum189/Report.md#the-connection-to-the-adelic-cone) is a written argument. This companion is separate from the archived version 0.1.0 release.

## Addendum 187 · Even a Point Requires an Explanation

[Lean project](Addendum187/README.md) · [Proof guide](Addendum187/Theorems.md) · [Theorem index](Addendum187/Index.md) · [Verification record](Addendum187/Verification.txt)

[Addendum 187](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-187-even-a-point-requires-an-explanation.html) distinguishes a complete period record from a complete sequence of satellite attachments. Under the geometric hypotheses in the addendum, any finite prefix still permits a continuum of points. [Corollary 187.3](Addendum187/R2D187/Recovery.lean#L104) gives the exact number left by one missing rotation. The [extension to arbitrary omissions](Addendum187/R2D187/Omissions.lean#L54) characterizes when the point remains identifiable.

The companion proves the two Koch limits directly and states the external satellite geometry and shrinking estimate explicitly. Lean 4.19.0 checked 135 named theorems and 24 application examples.

**[What counts as one unit?](UnitResolution/README.md)** · [Research note](UnitResolution/Report.md) · [New proofs](UnitResolution/Index.md) · [Verification](UnitResolution/Verification.txt)

The second companion to Addendum 187 fixes the compatible realizations and varies the unit of counting. Omitting a denominator-five rotation leaves four complete attachment histories. For connected, separated nests it also leaves four connected components in the fixed-period locus. Counting exactly four individual parameters requires a geometric argument. The new project checks that implication from Jaswal’s two bounds and gives examples showing what the counting relations alone permit. It adds 130 named theorems and 18 examples.

## Addendum 186 · Enclosing compatibility before compositional design

[Lean project](Addendum186/README.md) · [Proof guide](Addendum186/Theorems.md) · [Theorem index](Addendum186/Index.md) · [Verification record](Addendum186/Verification.txt)

[Addendum 186](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html) establishes exact composition of enclosing continuation profiles, the distinctions that must survive replacement, and conditional native multiplicity composition under an explicit domain factorization. The FormalGen benchmark provides a computational application.

The companion contains 805 named theorem declarations, including 375 replay checks and 375 corresponding finite exclusion theorems (12,404 certificate steps). All were checked locally using Lean 4.19.0 and matching Mathlib, and the named-theorem audit found no unsupported axioms. The source-model translator, symbolic compiler, and timing experiments are independently tested, not universally kernel-certified. The local reproduction script and original research checkpoints are included.

## Recovery and substitutions at the two horizons

[Lean project](HorizonSubstitutions/README.md) · [Proof guide](HorizonSubstitutions/Theorems.md) · [Theorem index](HorizonSubstitutions/Index.md) · [Verification record](HorizonSubstitutions/Verification.txt)

A reading can preserve a relationship exactly while leaving both factors unresolved. In the [paired example](HorizonSubstitutions/R2DProofs/ThreeLevels.lean), 144 local closures admit four groups of 36 or three groups of 48. A subordinate interval of three steps in the first case and four in the second gives the same product with the directed recurrence ratio. The proofs specify the allowed comparisons and identify additional measurements that distinguish the alternatives.

This companion extends Addendum 185 with 111 results on recovery and 104 on substitutions. The 20 new modules include a [test for repeated comparisons](HorizonSubstitutions/R2DProofs/JointContinuations.lean) and [opposite limits from one observing boundary](HorizonSubstitutions/R2DProofs/OppositeLimits.lean). Run `python3 HorizonSubstitutions/verify.py --get-cache` with Lean 4.19.0 and Python 3.10 or later.

## Addendum 185 · Recursive replacement, finite resolving power, and the two readability horizons

[Lean project](Addendum185/README.md) · [Guide by section](Addendum185/Theorems.md) · [Theorem index](Addendum185/Index.md) · [Verification record](Addendum185/Verification.txt)

[Addendum 185](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html) starts with a counter that must recognize the twelfth closure. Counting the starting position, this requires thirteen distinguishable positions when equal records stay equal after the same permitted step. The [comparison proof](Addendum185/R2DProofs/Addendum185.lean) gives the least capacity required to measure two positive counts in separate trials. The [recovery examples](Addendum185/R2DProofs/Recovery185.lean) show when a surviving relationship still determines an answer after a direct comparison fails.

The 20 theorems written for Addendum 185 and 121 supporting results appear in 13 additional modules. Run `python3 Addendum185/verify.py --get-cache` with Lean 4.19.0 and Python 3.10 or later.

## Recursive replacement and the limit of successive distinctions

[Lean project](ReplacementClosure/README.md) · [Proof guide](ReplacementClosure/Results.md) · [Theorem index](ReplacementClosure/Theorems.md) · [Verification record](ReplacementClosure/Verification.txt)

Two positions in the cycles of Addendum 171 share the readings 1 and 2. The next cut is 13 in one cycle and 3 in the other. [Lean checks all 20 positions](ReplacementClosure/R2DProofs/CycleCuts.lean). The current cut distinguishes 15 classes, one successor distinguishes 19, and two distinguish all 20.

The companion proves when successive comparisons must stop separating earlier classes. Each stage can preserve every old ratio while introducing new distinctions. For nested finite classes with every parent represented, splitting eventually stops exactly when one assignment of positive integer counts is consistent across all stages.

The project adds 142 public theorems and lemmas in 13 modules. Run `python3 ReplacementClosure/verify.py --get-cache` with Lean 4.19.0 and Python 3.10 or later.

## Addendum 183 · Enclosing compatibility and the spectral value

[Open the Lean proofs](SpectralCompatibility/README.md) · [Proof guide](SpectralCompatibility/Guide.md) · [Theorem index](SpectralCompatibility/Index.md) · [Verification record](SpectralCompatibility/Verification.txt)

[Addendum 183](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-183-enclosing-compatibility-and-the-spectral-value.html) interprets the spectral functional as a numerical projection of enclosing compatibility. Under the stated spectral assumptions, permitted comparisons and calibrated shared indices determine exactly which values can occur together. The [switch proof](SpectralCompatibility/R2DSpectral/ParityConverse.lean#L209) shows that 6,305 partial counts leave exactly three positive integer multiplicity tables. The project has 133 public theorems and 20 private supporting theorems. Run `python3 SpectralCompatibility/verify.py --get-cache` from the repository root with Lean 4.19.0 and Python 3.10 or later.

## Addendum 182 · Counting before the shared index

[Open the new Lean project](ArithmeticTensorGeometry/README.md) · [Theorem index](ArithmeticTensorGeometry/Index.md) · [Verification record](ArithmeticTensorGeometry/Verification.txt)

This development proves that counting compatible directions and recording whether any qualify give different diagonal tensors on exactly the same support. It includes 122 public theorems and 20 private supporting theorems. From the repository root run `python3 ArithmeticTensorGeometry/verify.py` with Lean 4.19.0 and Python 3.10 or later. The proofs use the standard library.

These companion projects were added after the archived v0.1.0 release. The release details and reproduction steps below describe that earlier collection.

## A starting example

Five places are occupied by members of two classes. Both classes must appear and A must be in the majority. The enclosing identity permits two profiles.

| Occupied A | Occupied B | Compatible assignments | Allowed changes of one place |
|---:|---:|---:|---:|
| 4 | 1 | 5 | 4 |
| 3 | 2 | 10 | 2 |

If any compatible assignment can replace any other, each assignment has fourteen alternatives. That comparison leaves the occupied profile undetermined. If the enclosure permits changes of one place at a time, the number of possible changes distinguishes the profiles. Individual places remain interchangeable within each profile.

[Read the example](PartI/OccupiedExpression.md) · [Inspect the proof](PartI/R2DPartI/FivePlaces.lean)

## Scope of v0.1.0

The [six-postulate study](PartI/SixPostulates.md) gives conditions sufficient for P1–P5, converses in specified models and counterexamples when assumptions are weakened. One construction combines the five equations with a two-level hierarchy and a supplied terminal order. The proof explains how an orientation propagates under specified links. Its physical origin in P6 remains a premise.

| Lean project | Named theorems | Examples | Entry point |
|---|---:|---:|---|
| [Part I and selected addenda](PartI/README.md) | 878 | 88 | [Proof map](PartI/SixPostulates.md) |
| [Addendum 181](Addendum181/README.md) | 28 | 10 | [The two-switch experiment](Addendum181/R2D181.lean) |
| **Total** | **906** | **98** | [All declarations](Index.md) |

The totals include supporting lemmas. Five additional Python checks enumerate finite cases separately. The [coverage notes](Coverage.md) distinguish formal results, model assumptions and open work. Parts II–IV have no dedicated formalization here.

## Verify locally

Install [Lean via Elan](https://lean-lang.org/install/), Git and Python 3.9 or newer. From this directory run the following command.

```sh
python3 verify.py --get-cache
```

The first run requires network access to fetch the pinned toolchain, packages and precompiled Mathlib dependencies. Use `python3 verify.py` for a configured checkout. On Windows, the Python launcher can be invoked with `py -3`. The script builds both Lean projects, checks the examples, compares both dependency audits with their saved reports and runs five finite enumerations. A successful run ends with the following line.

```text
PASS. 906 named theorems, 98 Lean examples and five separate Python checks.
```

See [reproduction and audit details](VERIFYING.md), the [local verification record](Verification.txt) and the [release notes](RELEASE.md).

## Citation and provenance

Baker, Josh E. *R²D Formal Foundations*. Version 0.1.0. Computer software. Zenodo, 2026. [10.5281/zenodo.25457718](https://doi.org/10.5281/zenodo.25457718) · [Citation metadata](CITATION.cff).

Josh E. Baker is the author of the software. Josh E. Baker and Julie A. Ellsworth are the authors of the [R²D canon](https://r2dscience.github.io/r2d-canon-publication/). The [source record](Sources.md) fixes the canon revision used for this comparison. Part I governs the primitive definitions. The formalizations are a separate research companion.

AI assisted with formalization, documentation and testing. The Lean checks establish the stated implications under their hypotheses. Whether the models describe a physical system is a separate scientific question.

Copyright © 2026 Josh E. Baker. All rights reserved for the software, reports and documentation. See the [rights notice](LICENSE).

