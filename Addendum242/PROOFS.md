# Addendum 242 · Proof guide

[Manuscript](text/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md) · [Theorem index](THEOREMS.md) · [Dependency audit](verification/axioms.txt)

## The observation being tested

The type X contains admitted histories. A function q gives the observer’s entire record for the specified comparison. A Tally contains the natural counts N and L with L positive. SameRate compares the two directed recurrences by cross multiplication. ReadsRate says a function on attained records can return a representative of the ratio. Hidden supplies two histories with the same record and different ratios. This is exact determination. Computational cost and experimental precision are separate questions.

The [source definitions from 241](lean/Readability.lean) support two different tests. Retains compares one value on histories with a common record. ReadsRate compares a ratio, allowing both numerator and denominator to vary. The theorem determined_iff_constant in [Comparison.lean](lean/Comparison.lean) connects the latter to pairwise agreement. A record refined by further observations preserves any successful determination. An old witness of unreadability can fail when two formerly identical records become distinguishable.

## From the paper to Lean

| Manuscript result | Main declarations | What the proof checks |
|:---|:---|:---|
| 242.1 | [Calibration](lean/Calibration.lean) · elementary_step, endpoints_recover, ratio_iff. [Horizon](lean/Horizon.lean) · four_endpoints, elementary_ratio_iff, incompatibility | Baselines cancel. The spacing ratio agrees on a record exactly when the recurrence agrees. The common unit may change between histories. |
| 242.2 and Corollary 242.2.1 | [Horizon](lean/Horizon.lean) · observed_gaps_iff, recovery_iff_step_ratio. [Comparison](lean/Comparison.lean) · paired_equality, relative_steps_iff, matched_skips, hidden_requires_hidden_steps | For positive counts and a readable gap ratio, recovery of the recurrence is equivalent to recovery of the relative step count. Equal step counts suffice. |
| 242.3 | [QuantumSpacingAndRecurrence](lean/QuantumSpacingAndRecurrence.lean) · matching_repeated_tests. [Comparison](lean/Comparison.lean) · all_marks_match, whole_trace_hidden, ratio_survives, steps_hidden, elementary_mark_recovers | The full functions of the test index agree for every final mark. One extra elementary measurement distinguishes the histories. |
| 242.4 | [QuantumSpacingAndRecurrence](lean/QuantumSpacingAndRecurrence.lean) · rate_at_fixed_local, separation_iff, positive_overlap, all_positive_iff | At a fixed local tally and reference, a normalized reading determines the count exactly when the allowed sets of readings for distinct counts are disjoint. |
| 242.5 | [Selection](lean/Selection.lean) · first_overlap, overlap_iff, overlap_through_iff, cap_one_and_two | All occupation pairs giving an overlap are common multiples of the reduced pair. The cap threshold is sharp. |
| 242.6 | [Selection](lean/Selection.lean) · fits_iff_dvd, primitive_pair_iff, unique_iff | Unrestricted positive steps give the divisors of the greatest common divisor. A coprimality guarantee selects that greatest common divisor. |
| 242.7 | [Gains](lean/Gains.lean) · passage, count_iff_mean. [Connection](lean/Connection.lean) · gain_per_observed_step, count_and_mean, mean_iff_step_ratio, joint_reading | The additive balance at each step and the measured gaps yield an invariant. At fixed branching and nonzero area change, all three recovery conditions are equivalent. |

## Where the physical assignments enter

**Cycle calibration.** The physical hypothesis identifies the two elementary energy spacings with $Nu$ and $Lu$, where $u=h/T$ is common and nonzero in one history. Lean represents a multiple by repeated addition. AddLaws and ProductLaws state the algebraic assumptions needed to cancel common terms and compare products. The proof uses neither a separately readable $h$ nor an independent reading of $T$. A generic frequency measurement supplies no identification of which cycle it counts.

**Repeated tests.** The two histories have the same initial and final multiplicities, local tally and terminal mark. The complete record in the model adds the enclosing test function $r\mapsto Nar$ in common units. The local test returns $4r$ in both histories, so it is already determined for every test index. Lean proves equality of the enclosing functions for all natural $r$. The [independent check](checks/reproduce.py) enumerates the continuation maps from §241.6 and explicitly includes both channels through test 256. The choice of available tests is an assumption. A test known to advance each history by one occupation refines the record.

**Counting occupations.** The set of admissible count and occupation pairs is supplied by the enclosing comparison. In 242.4 the relation S can vary with the candidate count. The bound in 242.5 and the extra guarantee in 242.6 concern specific choices of that relation. The proof of the divisor criterion assumes no additional restriction on the positive counts either.

**Joining area and energy.** In joint_reading the symbols m and z denote log multiplicity and the log mean number of sources at each step. The assumptions include a step balance, the average v of those log means, a common log branching B, and a gain g satisfying $g+v=B$. The endpoint difference is D. The proof invokes passage to obtain $D=Ng$ and observed_gaps_iff to translate the calibrated ratio. It then proves agreement of $bg/a$ by cross multiplication and both equivalences for the same record. The invariant alone uses gain_per_observed_step and permits zero area change. The equivalence with the mean needs $D\ne0$.

Under the manuscript’s logarithmic interpretation $v=\ln\bar\mu$, $B=\ln p$ and $D=\Delta\mathcal A_H/(4\ell_P^2)$. The application uses injectivity of the real logarithm on positive values. Lean checks the additive relations under explicit laws. The choice of these physical variables, the horizon calibration, the real logarithm interpretation and the availability of the postulated transitions remain inputs.

## Independent checks

[reproduce.py](checks/reproduce.py) computes energy differences from absolute levels with different starting occupations and offsets. It also enumerates the two finite histories, occupation restrictions, overlap thresholds, divisor candidates and joint readings. It uses integer arithmetic and rational fractions. Logarithmic examples use units of $\ln 2$. The finite checks exercise the examples. The general statements are proved in the Lean modules.
