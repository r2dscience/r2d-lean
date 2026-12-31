# Geometry Before Observation

The [illustrated addendum](addenda/addendum-263-geometry-before-observation.md) begins with six ways to fill two places in a row of four. The proofs keep three quantities separate throughout. A count of permitted assignments gives a multiplicity. A count of observations gives a record length. A transition weight counts outcomes of a specified exchange rule.

## Figures 1 and 2 · From one row to two

In [Multiplicity](R2D/Multiplicity.lean), the exhaustive duplicate-free list of sixteen rows has column heights $1,4,6,4,1$. The middle column is precisely the list that will be sampled in Figure 3B. With peak normalization and the stated spacing, the four-place area squared is $32/9$.

For arbitrary lists the test on a Cartesian product counts the product of the separate test counts. An exact copy applies both tests to one entry. A single-row test gives the same normalized weight for either coordinate in both constructions when the row list is nonempty. The central pair has 36 assignments under free pairing and six under exact copying. The off-diagonal reading $(1,2)$ has 24 assignments in one construction and zero in the other.

[Analytic](Analysis/Analytic.lean) proves the exact Wallis product identity for the square of the normalized count area. Its limit is $\pi$. Independently, the integral of the peak-normalized bell has square $\pi$. [Profile](Analysis/Profile.lean) proves that the relative height tends to $\exp(-x^2)$ for any signed sequence with $k_m/\sqrt m$ tending to $x$. For free pairing, the product of the two limiting profiles has circular contours.

## Figures 3A and 4 · A ruler and a walk

[Grid](R2D/Grid.lean) evaluates two integer tests bracketing the threshold. Its monotonicity and box exclusion results check that no qualifying pairs were left outside the search. A site gets counted once even if many assignments give that reading.

[GridBridge](Analysis/GridBridge.lean) proves that the falling and rising products give the binomial ratio after clearing denominators. For any certified grid the test agrees at every signed site with the joint relative multiplicity threshold $1/e$. The three grids have 9, 101 and 405 distinct sites. For fixed positive area the step $\sqrt{A/N}$ strictly decreases as $N$ increases and tends to zero.

The scaled test eventually agrees with the unit-disk criterion along sequences approaching points strictly inside or outside the circle. This conclusion does not decide a sequence converging to the exact boundary. The area normalization and the geometric limiting argument are discussed further in [Addendum 198, §§1–2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html).

For the 101-site case the 32 listed sites exhaust the edge. Consecutive sites advance counterclockwise, with a step of at most one grid unit on each axis. Lean checks all 32 squared distances and the return at every tick plus 32. This is a constructed example of a varying distance under a fixed rule.

## Figures 3B and 5 · Pictures and time

[Exchange](R2D/Exchange.lean) checks the three snapshots in Figure 3B and one possible continuation. Every exchange preserves the full-row count. Under independent uniform selection at each tick, any two arrangements with the same left count give the same probabilities for the next left count. This is strong lumpability for the left count.

In Figure 5, `left_multiplicities` counts the six arrangements by left reading. The resulting weights are 1, 4 and 1. The theorem `stationary_weights` checks all 24 pairs of an arrangement and an exchange choice. Their outcomes have weights 4, 16 and 4. The normalized distribution is unchanged. The [counting notes](Notes/Counting-notes.txt) derive the long-run weights from the transition table. Conditioning on a particular first reading asks a different question.

| Question | Eligible cases | Cases giving one | Fraction |
| --- | ---: | ---: | ---: |
| Equal weights on the six arrangements | 6 | 4 | 4/6 |
| Starting at one, read one after one tick | 4 | 2 | 1/2 |
| Starting at one, read one after two ticks | 16 | 12 | 3/4 |
| Starting at one, stay at one at both ticks | 16 | 4 | 1/4 |

The clock fixes the number of exchanges per second. Multiplicity alone supplies neither a transition kernel nor an exchange rate.

## Figure 5 · What a spot records

[Observation](R2D/Observation.lean) proves the update to a detector histogram and a general recovery test. If two admissible inputs agree on the record and differ in the requested distinction, every rule reading only that record fails on at least one input. Duplicating the same record does not remove that ambiguity. New independent observations can improve estimates of a distribution. A two-class example shows how one spot can be compatible with different weights.

The [analytic calculation](Analysis/Analytic.lean) derives the relative-phase intensity by expanding a coherent sum. A half-turn negates the interference term, and the two intensities sum to twice the phase-independent part. Equal intensities at opposite phases also illustrate why a single intensity need not identify a unique phase.

The detector map and coherent addition are modeling inputs. The recovery theorem is conditional on indistinguishability in the available record. It does not posit a pre-existing trajectory. The displayed detections are simulated. No experimental conclusion or position–momentum uncertainty inequality is inferred from counting alone.

## Reproduce and inspect

[Finite declarations](THEOREMS.md) · [Real-analysis declarations](Analysis/THEOREMS.md) · [Independent arithmetic and artwork checks](checks/record.py) · [Instructions](README.md)

The source revision preceding this addendum is [the canon through Addendum 262](https://github.com/r2dscience/r2d-canon-publication/tree/af19c7ca08bba0c3eee4ea431ea5f900bf8c8f54). The analytic study extends the binomial argument in [the Lean companion to Addendum 198](https://github.com/r2dscience/r2d-lean/blob/d9a9c56713861e4644b89ac1d78caabf64bf5eb3/Addendum198/R2D198.lean).
