# Enclosing identity and occupied expression

[Six-page guide](R2D-Occupied-Expression.pdf) · [Theorem index](Theorems.md) · [Checked dependencies](audit.txt) · [Previous study](CarriedOccurrences.md)

An enclosing identity determines occupancy when every pair of compatible expressions that the identity identifies has the same occupied counts. This is the factorization test in [Carry.lean](R2DPartI/Carry.lean). The substantive work is to start from independently specified comparisons and see whether they force this factorization. No occurrence frequency, information content or persistent microstate trajectory enters the tests below.

## The five occupied places

Both classes must occur and A must be in the majority. The same enclosing occurrence admits 15 simultaneous assignments. The same eight events map to the same native alternatives in every assignment. Each class has two alternatives and four occurrences. Thus exact P1 holds at the level of these ratios. There is no large-count limit in this example.

| Occupied A and B | Number of assignments | Other admissible assignments | Admissible changes of one place |
|---|---:|---:|---:|
| 4 and 1 | 5 | 14 | 4 |
| 3 and 2 | 10 | 14 | 2 |

[StructuralExample.lean](R2DPartI/StructuralExample.lean) proves the two profiles, fixed occurrence map and fixed mode, along with the incompatibility of any common bias for both profiles. Across the entire catalogue, counting each place in each assignment gives 50 A and 25 B. The ratio 2 to 1 fits neither five-place configuration. This illustrates why the ratio counted across all possibilities requires a separate justification before being applied within one structure.

[FivePlaces.lean](R2DPartI/FivePlaces.lean) starts both comparisons with the same label. Under whole replacement every admitted assignment remains equivalent at every stage of [StableReading.lean](R2DPartI/StableReading.lean). Under single-place change the final equivalence is exactly equality of occupancy profiles. The theorem `recovery` combines the positive result and the counterexample. The recovered counts leave the individual places interchangeable within a profile.

## How many comparisons suffice

The parent permits between 1 and m places in B among N places, with 2m smaller than N. Count ordered choices of a single place to change at each step, remaining in the parent after every change. A place can be selected again. No identities are assigned to constituent objects across configurations. The ordering specifies nested compatibility tests.

- [CountedChanges.lean](R2DPartI/CountedChanges.lean) derives the recurrence from the accepted assignments themselves. Theorems `iff_equal` and `insufficient` give the exact identification test and examples defeating every shorter initial sequence.
- [MajorityDepth.lean](R2DPartI/MajorityDepth.lean) proves the sharp worst-case depth ⌊m/2⌋ for the list of totals at depths 1 through that bound. It makes no minimality claim about other ways of comparing assignments. With nine places and m = 4 the two interior counts give 9 and 9 choices at depth one, then 79 and 51 at depth two.
- [SimultaneousChoices.lean](R2DPartI/SimultaneousChoices.lean) examines an alternative permitting every independent joint substitution. The counts by number of replaced places recover the multiset of local numbers of alternatives. Distinct classes must have distinct such numbers for this to distinguish arbitrary occupancy profiles.
- [ExchangeTest.lean](R2DPartI/ExchangeTest.lean) examines every possible bijection of places with roles. A sum of contributions is invariant exactly when each contribution separates into a place term and a role term. For all class counts to be invariant, either place or role alone must determine the class. The theorem `restricted_example` illustrates the scope of the full-exchange hypothesis.

## An exact test of P2

Use a nonempty finite family of configurations within a common parent. The counts of permitted continuations are always taken in that parent and may lead outside the narrower family. For each class i give a finite set of Tᵢ admitted extensions and specify the subset expressed in each configuration. Repeated types require distinct tags if the model counts them separately. Subset sizes agree with occupied counts. The total N is fixed, and both classes occur.

The comparison is from B to A. Use exact P1, positive counts, Kᵢ = Θᵢ/Wᵢ, independently calibrated Tᵢ = Θᵢ qᵢ with 0 < qᵢ ≤ 1, and ΔR = ln qᴮ − ln qᴬ. These give Δτ + ΔP − ΔR = ln(Tᴬ/Tᴮ). This realization of retention is an assumption about the comparison.

[PreservedExpression.lean](R2DPartI/PreservedExpression.lean), theorem `characterization`, proves that P2 holds in every configuration exactly when both conditions hold.

1. Each configuration has the same total number of permitted changes at each of the indicated depths. By `identifiable` this fixes the occupied count cᵢ in every class.
2. An admitted extension is expressed in the same number of configurations on average for A as for B. Here the average is over all extensions of its own class and includes any unused extensions.

[EnclosingCover.lean](R2DPartI/EnclosingCover.lean) counts pairs of a configuration and an expressed extension. With L configurations and class mean uᵢ, the count is L cᵢ = Tᵢ uᵢ. Thus the exact occupancy ratio is (Tᴬ/Tᴮ)(uᴬ/uᴮ). Once cᵢ is fixed, equality of the means is another form of the target ratio. A stronger independent premise is available if every extension participates in the same positive number of configurations. Theorem `derive` uses that premise. Determining whether the enclosure supplies it remains a physical modeling question.

[CoverExample.lean](R2DPartI/CoverExample.lean) uses the same W, ν, Θ and q in both families. The admitted sizes are six and four. Rows are indexed by r = 0, 1, 2, 3. The positions are numbered 0 through 4.

| Family | B positions | A extensions expressed | B extensions expressed | Mean A, B | Result |
|---|---|---|---|---|---|
| Equal coverage | r and r+1 | Indices matching the parity of r | Indices matching the parity of r | 2, 2 | 3 to 2, P2 holds |
| Unequal coverage | r | Omit the pair indexed by the parity of r | Only r | 8/3, 1 | 4 to 1, P2 fails |

The three A pairs in the second row are {0,1}, {2,3}, {4,5}. Both families express every extension at least once. In the first family, changing the parity of the extension simply exchanges the even and odd rows. For two extensions of like parity the same rows work. This directly pairs the completions without starting from the occupied ratio. In the second family the final A pair appears in all four rows and no B extension does. These examples vary the expression relation while retaining the parent and calibration data.

[ProfileLaw.lean](R2DPartI/ProfileLaw.lean) takes P2 as an assumption. Given the same edge data, positive profiles agreeing with P2 are proportional on each connected component. A fixed total on a connected graph fixes all counts. Reversing this implication to justify P2 would be circular.

## Addendum 171

[PositionWeights.lean](R2DPartI/PositionWeights.lean) tests fixed elementary weights assigned to the net mark of each block. In the specified circular passage, three divisions rule out nonzero nonnegative weights and five rule out nonzero signed real weights. This argument differs from the earlier [block contributions](R2DPartI/BlockOccupancy.lean) which assign a value to the whole word.

The separate [Python check](verify_occupancy.py) uses exact arithmetic. It checks the rank for each of 36 representatives and restores all 120 permutations of the letters per representative. All 4,320 named passages have a trivial space of invariant position weights. The number of distinct occupancy profiles with unit weights is 16 for 720 passages and 11 for the other 3,600. This enumeration is separate from Lean's proof for the specified passage.

## Reproduction

Run `python3 verify.py --get-cache` in the extracted archive root for initial setup, or `python3 verify.py` with dependencies already available. See the [verification record](../Verification.txt) and [source record](../Sources.md). These tests address finite structural comparisons. The correspondence of any such comparison to an experimental boundary requires separate evidence.
