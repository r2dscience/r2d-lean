# What the Lean proofs establish

The [article](addenda/addendum-262-two-states-within-two-states.md) introduces a distinction between counting the possible answers to a question and counting changes of answer over time. The [theorem index](THEOREMS.md) links the 26 named theorems and supporting lemmas to their declarations in the namespace `R2D.Addendum262`.

## 1. What the figure counts

In [Muscle.lean](R2D/Muscle.lean), a `Sample` pairs a muscle condition with the binding state of one selected myosin head. The two questions have different answer types. A head can be detached or actin-bound. The selected muscle conditions are relaxed and contracted.

The list `conditions` contains each muscle label once. Under each label, `panel` contains exactly one entry for each head state. The combined list `figure` therefore contains every displayed pair exactly once. These are alternatives on the page. Their frequency of occurrence in a muscle is a separate quantity.

The function `W` counts entries of an enumeration with a particular classification. This is the finite version of the fiber count used in [Addendum 261, §261.2](https://github.com/r2dscience/r2d-canon-publication/blob/04cfafad5780c860ef6f30b5d2d43daa464708c0/addenda/addendum-261-what-are-you-counting.md#L57-L72).

| Question in §262.5 | Enumeration | What is held fixed? | Size |
|---|---|---|---:|
| Which muscle condition? | Two muscle labels | The comparison as a whole | 2 |
| Which binding state of this head? | Four displayed pairs | A specified muscle label | 2 |

The theorem `two_within_two` computes both sizes. The second count refers only to the selected switch in this diagram. The number of arrangements of all the heads is outside this enumeration. The theorem `replacement_at_fixed_muscle` gives the most local instance of the paper’s argument. In either panel, moving from detached to bound contributes one change for the head and zero for the muscle.

## 2. Counting changes in a record

[Trace.lean](R2D/Trace.lean) starts with any observation function $f$ whose answers can be tested for equality. The function `changes f x xs` takes the initial sample $x$ and a list of subsequent samples. Each adjacent pair contributes zero for equality and one for inequality. The auxiliary `transitions` extends this convention to the empty list.

- `zero_iff_constant` characterizes zero changes by agreement with the first observation at **every** recorded position. Endpoint agreement alone is insufficient.
- `repeat_observation` shows why another reading of the same state adds nothing. `changes_append_one` isolates the contribution of the last pair.
- `step_triangle` bounds the direct comparison of two endpoints by the sum of the two comparisons through an intermediate observation. The other deletion results extend that bound to an arbitrary ordered subsequence, including one with neither original endpoint.

In §262.3, covering five rows changes the available record. Looking from the head column to the muscle column instead keeps every row and changes $f$. These are distinct operations.

## 3. Three returns and the general result

[Muscle.lean](R2D/Muscle.lean) builds the central example from an initial contracted, detached sample. Each complete return adds a bound sample followed by a detached sample. Every muscle entry remains contracted. The number of such returns is a parameter of a finite list.

| Record | Observations | Head changes | Muscle changes |
|---|---:|---:|---:|
| Central record for $n$ returns | $2n+1$ | $2n$ | 0 |
| Three returns | 7 | 6 | 0 |
| First and last only for $n>0$ | 2 | 0 | 0 |
| Extra detached samples with contracted muscle at both ends | $2n+3$ | $2n$ | 0 |
| Extra detached samples with relaxed muscle at both ends | $2n+3$ | $2n$ | 2 |

The base case $n=0$ contains one sample. The induction step adds two head changes and zero muscle changes. `cycle_return` proves the final sample equals the initial sample. `endpoint_undercount` proves strict loss of recorded head changes for every positive $n$. A return between the two displayed labels is the unit used here. The construction does not assign one ATP hydrolysis event to every return.

## 4. What can be inferred from one column?

[Windows.lean](R2D/Windows.lean) constructs the two extensions in §262.6. The two head columns are equal as **lists**, including order and repetitions. The muscle counts differ. A deterministic function must take equal inputs to equal outputs, so it cannot give both counts.

The result `two_windows_obstruction` takes an arbitrary predicate of admissibility and hypotheses that both records satisfy it. A physical law restricting the allowed histories could exclude one of them. This is why the theorem states exactly which histories must be allowed. The result leaves open statistical inference, additional measurements and grouping a more complete description using a specified classification.

## 5. Scope and independent checks

The publications cited in the article support the experimental account and the physical models. The table is a constructed example. Lean verifies the definitions, constructions and implications above. The proofs do not derive Hill’s empirical relation, infer a population from a drawing, identify a continuous trajectory between samples, or establish the history of the discovery.

[record.py](checks/record.py) reads the Markdown table, compares every running count, constructs the two extensions and checks every ordered selection of rows in all three records. There are $2^7+2^9+2^9=1152$ selections of positions. The script also verifies the supplied figure files. This check connects the printed example to the arithmetic, while the Lean results apply to arbitrary finite lengths.

The [Lean audit](verification/axioms.txt) reports at most propositional extensionality and quotient soundness. The package uses no project-specific axioms or unproved placeholders.
