# Addendum 216 • Proof guide

The three results concern a deterministic completion instrument. Each new question starts from an empty row. Order within a cycle matters. The starting point in a cycle may be changed to its required mark. The instrument reveals a single feasibility bit. A sample from a fixed row, a count of completions or an experiment that keeps previous choices in place supplies a different observation.

## 216.1 • Finite inquiry and measurement width

| Source | Main declarations | Scope |
|---|---|---|
| [Adaptive](R2D216/Adaptive.lean) | same_run, same_iff, resolves_iff | A deterministic observer can choose a question or stop using the complete ordered history. No finite adaptive procedure distinguishes two pointwise equal instruments. A single question where they differ suffices for two known rules. |
| [Threshold](R2D216/Threshold.lean) | no_adaptive_gain, q_separates, threshold, first_box | A request selects arbitrary marked positions. The free and paired rules are separable exactly above half the row. The catalogue instance first separates at 117. |
| [Transfer](R2D216/Transfer.lean) | c_valid, c_unpaired, c_separates, transfer_threshold, second_box | The return supplied by session C works above half for equal joint totals versus pairing. For 30 returns the first width is 16. |
| [Control](R2D216/Control.lean) | p_pairs, p_whole, control | The control admits both completions at every legal width of an even row. |

The six imported R2D214 modules define actual eight-position records, matching, cyclic re-marking and visits. The fixed-draw observation for randomized observers in §216.3 is a pointwise application of the deterministic proof. The model contains no stochastic process for ordinary human conversation.

## 216.2 • What the written rule misses

[Discovery](R2D216/Discovery.lean) works with nonnegative counts in the order A, B, C, D, E, F. The meaning of the six cycle types is checked independently against complementary rotations in verify.py.

- **loose_iff, paired_iff, minima** give exact feasibility for both rules. The argument extends the prescription to the specified full width.
- **refinement, discrepancy_iff** give inclusion and the necessary and sufficient condition for an error.
- **through_half, first_error, missed_case** give the minimum distinguishing width for positive $m$, the prescription with $m-1$ copies of A plus B and E, and the missed forecast of width eleven.

There is a direct count of the 560 false acceptances. Write $b=2u+1$ and $e=2v+1$. Put $x=\max(a,f)$ and $y=\max(c,d)$. Then $L=12$ gives $x+y+u+v=5$. There are $(x+1)^2-x^2=2x+1$ ways to attain the first maximum, and $2y+1$ for the second. Thus

$$
\sum_{x+y+u+v=5}(2x+1)(2y+1)=560.
$$

The files [Counts](R2D216/Counts.lean) and [exhaust.py](experiment/exhaust.py) check the sum and the direct census by different methods.

## 216.3 • Certifying the whole rule

The target is the set of admitted complete multisets. Each alternative may change that set arbitrarily as long as all requests of width at most four remain feasible. Costs count additional calls on the path where the true rule is pairing. A one-question separation applies when only two specified rules are in contention. The number 426 gives neither a universal learning cost nor a requirement for achieving the eight forecasts.

1. [Private](R2D216/Private.lean) proves **minimalForbidden_iff** for arbitrary even width. In **contains_minimal** each failed request contains one of these obstructions. Theorems **private_extension** and **private_test** give a full extension containing only its starting minimal refusal. Several different extensions can work for a given refusal.
2. [Certificate](R2D216/Certificate.lean) proves **transcript_lower_bound** and **one_row_bound** for an indexed family of single-row edits with the stated separation and coverage conditions. **certificate_suffices** shows that the positives and a negative cover establish the whole admitted set.
3. [Counts](R2D216/Counts.lean) checks three explicit finite sums by kernel reduction. The four indices in **good_weight** distribute six pairs. In **minimal_weight** they distribute seven required pairs. Every nonempty unlike group has two possible orientations, and a self-complementary group of size $u>0$ requires $2u-1$ occurrences. Terms wider than twelve are excluded. **certificate_weight** evaluates the sum of 84 and 342.
4. The manuscript proves the correspondence between the terms of these sums and the complete rows or refusals, and applies the abstract lower and upper bounds. This last synthesis is a written proof with computational checks. There is no claim of a single end-to-end Lean theorem for the pilot.
5. [certificate.py](certificate.py) directly enumerates all 6,188 full rows. It generates the downward closure of the 84 accepted rows, computes inclusion-minimal refusals by single deletions and checks all 6,104 other rows for coverage. Each minimal refusal has a full extension containing it alone among the minimal refusals. For one chosen extension per refusal, the sets of negative answers changed by adding the extension are pairwise disjoint. Every old request has at least ten completions. Removing a single good row leaves those answers unchanged.
6. The [question table](verification/questions.csv) lists every request of one optimal test, its true answer and one single-row change that forces this answer to flip. The verifier also runs all 426 requests through the original eight-reading instrument.

## How many rules fit the twelve observations?

Among the five NO replies, twelve A is already excluded by seven A, and six A with six C is already excluded by four A with four C. The remaining exclusions are complete rows with at least seven A, at least four A and four C, or at least five A and five B. The numbers of rows in those three groups are respectively $\binom{10}{5}=252$, $\binom95=126$ and $\binom75=21$. The first two groups overlap in six rows, the first and third in one. No other intersections occur. This gives $252+126+21-6-1=392$ exclusions.

Keep all 84 paired rows. The remaining $6188-392-84=5712$ rows can be added in any subset. No such addition changes an original yes or contains an original no. They also preserve all old readings. The resulting $2^{5712}$ sets give a lower bound because other compatible rules might drop some paired rows. This statement uses the twelve original questions only.

## Verification boundaries

The [axiom audit](verification/axioms.txt) permits only propext, Quot.sound and Classical.choice. The [run log](verification/run.txt) records the clean build and rechecks. The five guided judgments about the quality of the submitted explanations are preserved human-readable assessments made by the AI administrator. The pilot establishes no psychometric norm.
