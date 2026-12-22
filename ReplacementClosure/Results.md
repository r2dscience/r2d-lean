# R²D Formal Foundations

## Recursive replacement and the limit of successive distinctions

22 December 2026 · [Project overview](README.md) · [Theorem index](Theorems.md)  
Software by Josh E. Baker · Canon by Josh E. Baker and Julie A. Ellsworth

**Recursive replacement alone does not preclude an indefinite sequence of new distinctions. Two realizations can count as One for every comparison already made, yet differ in a relationship that the next enclosure distinguishes. Their individual identities can remain unreadable throughout.**

There is a precise exception. When the original classification is sufficient for every permitted continuation, no repetition of those continuations can separate two realizations in the same class. The issue is the completeness of the relation the boundary carries forward.

### 1. The example already in Addendum 171

Take the four cycles in [§171.7](https://github.com/r2dscience/r2d-canon-publication/blob/c909f95608d57a987d89edf1b92f14096fd7d3b3/addenda/addendum-171-what-counts-as-one-replacement.md). There are 20 positions in the table and 15 distinct cut labels. In cycles I and III the passage from cut 1 to cut 2 has the same net consequence. The two positions at cut 1 also agree on what comes next. They differ on the second continuation.

| Cycle | Current cut | Next cut | Following cut |
|---|---:|---:|---:|
| I | 1 | 2 | 13 |
| III | 1 | 2 | 3 |

Lean checked all 20 positions. The current cut distinguishes **15 classes**. Including one successor distinguishes **19**. Including two successors distinguishes **20**. At that point all further comparisons in the supplied cycles are determined.

The two readings of cut 1 were equivalent for the first comparison. The enclosing cycle determines which continuation is compatible. The intervening subordinate path can remain unresolved. These counts use the four specified cycles and do not optimize over other tables.

**Lean** — `CycleCuts.distinct_counts`, `last_pair`, `diverging_cuts`, `window_iff`, `first_stable`.

### 2. Preserving a distinction and preventing a split

[Part I §§3.8.5–6 and Axioms 3–6](https://github.com/r2dscience/r2d-canon-publication/blob/c909f95608d57a987d89edf1b92f14096fd7d3b3/canon/part-i.md) distinguishes the enclosing occurrence, its admissible realizations and the meaning carried across a change of boundary. Different paths may carry the same label while permitting different continuations.

Use a declared enclosing comparison domain as in [Addendum 120 §§120.2–3](https://github.com/r2dscience/r2d-canon-publication/blob/c909f95608d57a987d89edf1b92f14096fd7d3b3/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.md) and [Addendum 139 §§139.7–9](https://github.com/r2dscience/r2d-canon-publication/blob/c909f95608d57a987d89edf1b92f14096fd7d3b3/addenda/addendum-139-observational-coherence-across-recursive-backgrounds.md). Let $p$ read an old relationship and $q$ read the new classification on those common comparison records. The implications run in two directions.

| Requirement | Condition for all admitted records $x,y$ |
|---|---|
| The new reading preserves the old relationship | $q(x)=q(y)\Rightarrow p(x)=p(y)$ |
| The new reading cannot split an old class | $p(x)=p(y)\Rightarrow q(x)=q(y)$ |

Preserving every old distinction still allows new distinctions. When both implications hold, the same classes remain readable up to relabeling. When the new result depends on additional enclosing context, that context must be included in a test of interchangeability.

We constructed two checks of this distinction.

**A fixed agreement rule.** Each pair of binary peers realizes either agreement or disagreement. Both 00 and 11 realize agreement. Both 01 and 10 realize disagreement. Every additional position can distinguish records identical at all preceding positions. Even the entire list of agreements cannot identify either member of any pair. Two records already equivalent in every old position remain equivalent under any identical extension. Any subsequent difference comes from a difference in the new relations.

**A change of native domain.** The owner at level $n$ admits $2^n$ classes, each with two native realizations. The next owner distinguishes one further binary relation. Every old class is recoverable from its two new classes. The future class is fixed by the old class together with the enclosing context. A change of the old source alone makes no difference at fixed context. Even the new native realization together with that context cannot recover the old source. We specified each whole finite comparison directly and checked that every adjacent comparison occurs within it.

The first construction uses Part I's actual recursive carry. The second tests the comparison between distinct native domains. Neither construction requires the subordinate microstate to persist as an object through the hierarchy.

**Lean** — `PeerTests.carries`, `peer_lost`, `nested`, `extension_iff`, `NativeContexts.exact`, `survives`, `strict`, `lost`, `covered`, `chain_loss`.

### 3. The counting condition that ends refinement

Consider a nested sequence of **attained joint comparison classes**. Each stage has finitely many classes. Each new class has one parent, and every old class has at least one child. The projection forgets the additional distinctions.

**Strict splitting eventually stops if and only if there is one consistent assignment of positive integer multiplicities across all stages.** For every parent $s$ the assignment must satisfy

$$
w_n(s)=\sum_{t:\ p_n(t)=s}w_{n+1}(t).
$$

The forward argument counts the classes at a stage after the last split. Assign one unit per class there and thereafter. At every earlier stage, count the classes at that final stage compatible with each earlier answer. These weights satisfy the required sums.

Conversely, summing the equation over all parents gives the same finite total $T$ at every stage. Each attained class requires at least one unit. Starting with $m$ classes, at most $T-m$ stages can introduce a strict split. On a fixed finite domain the original fibers already supply these weights. Across changing native domains their existence is an additional consistency condition. The theorem alone does not identify the weights with each boundary's native $W$.

**Preserving all relative multiplicities is weaker.** In the binary construction, every old count doubles when the two new alternatives are regrouped. Every old ratio survives. The number of distinct outcomes can therefore grow as $1,2,4,8,\ldots$. Under unit counting of classes, preserving the ratios of all old classes forces at least a doubling at every strict step.

Any chosen finite depth $N$ even admits exact integer weights $w_n=2^{N-n}$ through that depth. The initial total is $2^N$. Extending the horizon changes that total. This is the difference between supplying a finite count for each comparison and supplying one finite count for all comparisons.

**Lean** — `ConservedSplits.conserved_iff`, `split_bound`, `double_or_more`, `exponential`, `finite_weights`, `no_conserved`, `NativeContexts.ratio`, `ReplacementClosure.native_weights`.

### 4. A stopping test for the specified continuations

A round starts with the distinctions that are already readable. For every permitted comparison, count the ways of continuing into each readable class. Keep the previous distinctions and separate any positions whose counts disagree. The argument includes unequal numbers of ways even when the same continuations are possible.

**One exhaustive round with no split guarantees that no later round can split a class.** Every test available for the next round was already available to the one just completed. The proof applies to a fixed family of comparison rules. Observing one more return or repeating a selected measurement is insufficient to certify that a round was exhaustive.

Let $R_n$ denote agreement through depth $n$. If each individual count consults only finitely many continuation positions, then

$$
R_\infty=\bigcap_{n\geq 0} R_n
$$

is the coarsest classification adequate for all the declared counted continuations. On the finite set of positions used by any one count, a sufficiently deep finite comparison already distinguishes every pair that will ever separate there. That is enough to prove stability of the complete classification, even when it has infinitely many classes.

The new Lean definition agrees at every finite depth with the earlier Part I `StableReading.same`. The extension counts represent relations among permitted comparison positions. The recursive carry symbol $\kappa$ retains its meaning as reclassification.

**Lean** — `CountedContext.partI`, `no_first_split`, `complete_iff`, `exhaustion_iff`, `LocalComparisons.coarsest`, `RefinementLimit.deadline`.

### 5. Every cycle can close while refinement continues

Give a cycle one marked position. At every position allow two interchangeable local realizations. The comparison counts both ways of passing to the next position in the complete pattern. It never distinguishes which realization occurred.

For a specified period $P\geq2$, the current mark and at most $P-2$ successor comparisons distinguish all $P$ positions. The bound is exact. On a 12-position cycle, ten successor comparisons suffice. With nine, two positions can still have identical unmarked readings. This attains the earlier bound of $K-m$ rounds with $K=P$ position classes and $m=2$ initial classes.

Now allow all finite periods. Two sightings of the mark determine the distance to the first mark and the period. **Every individual position is resolved after finitely many comparisons.** Neither local realization acquires an individual readable identity.

Nevertheless, after any number $n$ of successor comparisons, take a cycle of length $n+3$. Two starting positions lie $n+1$ and $n+2$ steps from the mark. They have agreed throughout the window, yet only the first will reach the mark at the next step. Both belong to the very same finite cycle.

Every finite window without a mark is compatible with some finite cycle. No finite cycle is unmarked forever. A different position can witness each further split. No single position has to remain unresolved indefinitely.

**Lean** — `RepeatedMark.window`, `FiniteCycles.returns`, `fixed_period`, `new_pair`, `full_eq`, `source_lost`, `unending`, `IndividualCycles.two_marks`, `missing`.

### 6. The precise condition for a uniform limit

Assume finitely many attained classes at each finite depth. The family of all admitted comparison positions can be infinite. Lean proves that a single finite classification adequate for all declared continuations exists **if and only if both conditions hold**.

1. **Each position is resolved at some finite depth.** Every position still agreeing with it at that depth agrees with it under all further comparisons.
2. **Every nested sequence of compatible classes has an admitted representative.** If a class is chosen at each depth and every later choice refines the earlier choices, some one position must belong to them all.

To see why these conditions suffice, suppose no common resolving depth exists. Some initial class must then contain positions requiring arbitrarily deep comparisons. It has finitely many subclasses at the next depth, so at least one of those subclasses has the same property. Continuing this choice gives a nested sequence. The second condition supplies a position in every chosen class. The first condition resolves that position at finite depth. At that depth its whole class is resolved, contradicting the construction.

The converse follows once an exhaustive round introduces no further distinction. Every position is then resolved, and any representative of a chosen class at that depth represents the entire compatible sequence.

The finite cycles satisfy the first condition and fail the second. For the opposite test, admit every infinite binary answer pattern as a mathematical comparison record. Every nested sequence of compatible prefixes has a representative. Each prefix still permits either next answer, so the first condition fails. These examples establish that neither condition alone suffices.

**Lean** — `CompatibleLimits.open_chain`, `criterion`, `IndividualCycles.local_but_no_uniform`, `AllPatterns.complete`, `open_at`, `ReplacementClosure.closure_iff`, `counts_iff`.

### 7. Where this leaves R²D

**What is replaced can remain permanently unreadable while the enclosing relation continues to supply new distinctions.** The same original classification cannot recover a source identity it has replaced. A later distinction requires a relationship that the earlier classification did not determine.

For a fixed finite comparison domain, the original multiplicities already bound all refinements. For the ruler and clock model, this is enough to justify a finite capacity for one such receiver. For a family of changing enclosures, recursive replacement alone supplies no common ceiling. The counting test is whether the whole sequence can be read as successive partitions of one conserved finite count. The equivalent comparison test is whether individual resolution and admission of all nested compatible classes hold together.

The counterexamples address what the replacement and comparison requirements entail. They assume neither an infinite physical hierarchy nor a physical calibration. Part I's postulate concerning the presently realized endpoints remains separate. No primitive information measure or computational resource enters these proofs.

### Verification

The companion includes 142 public theorem and lemma statements in 13 new modules and their R²D source dependencies. Lean 4.19.0 and mathlib v4.19.0 checked the project locally with warnings treated as errors. A clean rebuild passed all 13 application checks. Both audits gave the same results for 401 theorem declarations, including prior proofs, private lemmas and generated helpers. No project logical axioms or proof dependencies outside `propext`, `Quot.sound` and `Classical.choice` were found.

© 2026 Josh E. Baker. All rights reserved.
