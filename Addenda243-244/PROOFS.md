# Proof guide for Addenda 243 and 244

[243 manuscript](text/addendum-243-enclosing-multiplicity-in-quantum-gravity.md) · [244 manuscript](text/addendum-244-the-ontological-priority-of-enclosing-multiplicity.md) · [Declaration index](THEOREMS.md) · [Audit](verification/axioms.txt)

This guide distinguishes the hypotheses of each theorem from its conclusion. The census includes supporting lemmas. The [index](THEOREMS.md) links every named theorem to its source line.

## 243 · Enclosing multiplicity in quantum gravity

### Proposition 243.1 and the two counts of primaries

[**Spectrum**](lean/R2D243/Spectrum.lean) represents a Laurent series by its integer coefficients. `ModularFacts` takes two results of the analytic argument as hypotheses. The specified family is closed under subtraction. An element regular at the cusp is constant when the other modular and holomorphy conditions hold. The latter condition is written as the vanishing of every nonconstant coefficient for an element with no negative powers. Lean does not construct the compact modular curve or prove the analytic constancy theorem.

`fixed_by_principal_part` subtracts the normalized series, checks cancellation at every negative index, applies that regularity principle and restores the constant coefficient. The proof takes membership of the normalized series in the family as an input. `extremal_unique` sets the constant to zero.

The field classification comes from [Witten, §3, pp. 30–35](https://arxiv.org/pdf/0706.3359#page=31). The predicate `Split s p` records one stress tensor, one descendant for each of the $s$ weight-one primaries and $p$ new primaries. Lean computes both splits, proves their difference, and proves that $s$ and $p$ determine one another under that rule. The two rows make a comparison of conformal theories. Only the row with $s=0$ meets Witten’s specified vacuum condition.

### Equations (243.1) and (243.2)

[**FirstCounts**](lean/R2D243/FirstCounts.lean) computes six terms of $qj$ by truncated convolution using the supplied formulas for $E_4$ and the inverse product for the discriminant. The first six coefficients of the inverse binomial factor are checked by recurrence through degree five. The kernel verifies the coefficients 1, 744, 196884, 21493760, 864299970 and 20245856256. The identification of these modular expressions with $j$ is external. `Matches` states the low-degree match for any proposed positive count sequence.

`rotation_classes` checks the identification of two orderings. The list of strictly increasing pairs contains each admissible representative once. `triangular` proves the general formula for its length, so `two_passage_count` does not have to construct nineteen billion pairs. The [comparison module](lean/R2D243/Comparison.lean) proves that a word of first degree one has one passage and constructs an actual primitive two-passage word of bidegree $(2,2)$. Thus the obstruction to preserving length does not require the product identity.

### Theorem 243.2 and Corollary 243.2.1

[**Cycles**](lean/R2D243/Cycles.lean) uses positive increments and a finite label type for each passage. A cycle is primitive if it is nonempty and its cyclic starts have no duplicates. `primitive_iff_no_power` proves the equivalence with the proper-power criterion on nonempty words. `starts_copies_mem` and `repeated_distinct_starts` describe the starts of a repetition.

To avoid formal division, mark one of the first passage’s units in the first coordinate. A primitive cycle of bidegree $(u,v)$ occurring $d$ times contributes $u$ marks over all distinct cyclic starts. This is the integral form of the weight $1/d$ after multiplying by the total first degree $du$. The proof of `rooted_weight` sums the contributions of the individual starts.

Two explicit inputs remain in `positive_counts`.

1. `OrbitCatalogue` supplies a complete list of labeled rooted words at each positive bidegree, with no duplicates, and a list permutation identifying them with the starts of repetitions of the given primitive representatives. Lean checks the consequences of such an enumeration. The existence of a complete catalogue is an input. The permutation concerns words themselves, a stronger requirement than agreement of their total counts.
2. `DenominatorCoefficients` supplies the integral logarithmic derivative of the [Borcherds identity in Kang and Kim, equations (4.7)–(4.9)](https://www.math.snu.ac.kr/~mhkim/thesis/thesis_19.pdf#page=31). On the word side the coefficient is the count marked on the first passage. On the product side each common divisor $d$ contributes $(m/d)W_{(m/d)(n/d)}$. This hypothesis contains no primitive-cycle counts. The modular product identity itself is external.

`cycle_log_coefficient` calculates the corresponding divisor sum for the cycle counts. `exponents_unique` removes proper repetitions by strong induction on the positive first index. Together these yield equality with $W_{mn}$ at every positive bidegree under the two inputs.

[**Comparison**](lean/R2D243/Comparison.lean) connects those counts to the spectrum. Table entry $(i,j)$ in the zero-indexed representation is bidegree $(i+1,j+1)$. The first row recovers every positive coefficient. In [Spectrum](lean/R2D243/Spectrum.lean), `no_primary_decoder` rules out every function of that full table that could recover both primary counts. `recover_series_with_zero` proves sufficiency after restoring the constant. Neither modular invariance nor the vacuum rule follows from this table.

### Interference and the clock

[**Interference**](lean/R2D243/Interference.lean) represents amplitudes by pairs of scalar coordinates. It proves the polynomial identities for trace, norm, common phase, powers and the coherent and recorded outcomes. Normalized formulas assume a unit phase and a scalar half. The integer instance also checks the denominator-cleared identities, including the phase with coordinates $(3/5,4/5)$. The phase law, the choice of preparation and the quantum measurement rule are inputs. No exterior experimental access is assumed.

[**Clock**](lean/R2D243/Clock.lean) uses the existing [Addendum 241 decoder](lean/R2D243/Readability.lean). Periods $M$ and local closures $L$ are positive. Enclosing occurrences $N$ may be zero. `change_reference` proves the cross-product equivalence of agreement on $N/L$ and agreement on $N/M$ whenever $M/L$ agrees. `readable_iff_calibrated` proves Proposition 243.3 on all attained records. `horizon_excludes_calibration` gives the incompatibility for the same observer. The example admits two assignments with identical tracked counts. Identifying a physical period with one gravitational replacement or proving indistinguishability of complete exterior records would require a separate physical argument.

## 244 · The ontological priority of enclosing multiplicity

[**Classification**](lean/R2D244/Classification.lean) proves (244.1) and uniqueness of the induced law on the image. `admissible_iff` then proves there are exactly two classifications with the required balance, labels and transition rule. They agree at every time starting from $a$. `no_decoder` excludes recovery from that entire history and both local multiplicities. `substitution_decides` identifies the missing comparison.

[**Direction**](lean/R2D244/Direction.lean) constructs the same eight distinct implementation–mark pairs for both classifications. Direct counts give $(5,3)$ and $(3,5)$. `no_direction_decoder` rules out recovering the sign from the common record. The cross-product identity behind (244.2) is unconditional. Its additive reading takes ratio invariance and the product-to-sum law as explicit inputs. For the sign reversal in (244.3), strict increase and the zero reading at unity suffice. These laws apply to the ordinary logarithm. Its analytic construction is outside the project.

The historical comparisons, attribution of ontological priority, and the physical realization postulates are distinct from the propositions checked by Lean.

## Separate numerical checks

[Python](checks/reproduce.py) computes coefficients independently through positive index 64, removes repeated rooted contributions with exact rational arithmetic, and checks all 64 bidegrees from 1 through 8 on each axis. It also checks the rounded entropy values, samples the two-level phase formula in floating point, checks clock ratios exactly and exhausts the 16 binary classifications. These computations supplement the general arguments.
