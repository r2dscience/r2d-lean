# Addendum 227 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-227-which-end-of-a-passage-is-later.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#verify-the-project)

Simultaneous reversal preserves the comparisons of Addendum 226. Under Postulate 5, a whole background count required at an intermediate cut can distinguish two chronologies even when both give whole counts at the endpoints.

## Scope of verification

The project contains 30 named theorems. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Simultaneous reversal, endpoint comparison, reciprocity and the marked-end bound | [Orientation](Orientation.lean) |
| Reduced ratios, divisibility at all cuts and both orders of the example | [Cuts](Cuts.lean) |
| Repeated factors, complete integer solutions and the fixed-start obstruction | [Repetition](Repetition.lean) |

The logarithmic interpretation, the strict reference result of Addendum 226 and the physical identification of an enclosing background are used in the text.

## Results by section

**227.1, 227.3–4 · Orientation**

Reversal is tested on integer reports. Background equations use positive counts and cross multiplication.

**227.5–6 · Cuts**

Reduced cumulative fractions determine all the cuts. Adjacent cuts recover the segment equation and conversely.

**227.7 · Orientation**

Between equal endpoint counts a nondecreasing reading is constant. A constant positive comparison forces equality of the two leg counts.

**227.7 · Repetition**

The reduced product supplies the required starting divisor and all possible whole counts.

**227.8 · Orientation**

A reversed reading toward a finite positive mark has a finite budget for strict decreases.

## Source declarations

### Orientation

[`interval_symmetric`](Orientation.lean#L15) · [`reverse_both`](Orientation.lean#L18) · [`reverse_one`](Orientation.lean#L22) · [`orientation_exclusive`](Orientation.lean#L27) · [`strict_pass`](Orientation.lean#L35) · [`at_most_one`](Orientation.lean#L42)

[`reciprocal`](Orientation.lean#L47) · [`never_decreases`](Orientation.lean#L50) · [`compose`](Orientation.lean#L55) · [`constant_between`](Orientation.lean#L64) · [`equal_legs_of_return`](Orientation.lean#L70) · [`segment_example`](Orientation.lean#L73)

[`decrease_budget`](Orientation.lean#L84) · [`finite_bound`](Orientation.lean#L93) · [`marked_end`](Orientation.lean#L99)

### Cuts

[`fit_one`](Cuts.lean#L22) · [`multiple_iff`](Cuts.lean#L33) · [`listed_order`](Cuts.lean#L43) · [`reverse_order`](Cuts.lean#L47) · [`simultaneous`](Cuts.lean#L52) · [`adjacent`](Cuts.lean#L69)

[`expand_cut`](Cuts.lean#L79) · [`divisors`](Cuts.lean#L92) · [`ambiguity_examples`](Cuts.lean#L94)

### Repetition

[`total`](Repetition.lean#L9) · [`starting_divisor`](Repetition.lean#L17) · [`form_of_run`](Repetition.lean#L27) · [`realize`](Repetition.lean#L39) · [`positive_values`](Repetition.lean#L46) · [`obstruction`](Repetition.lean#L50)

## Independent checks

The order test uses the directional assignment of the Second Law. Independent checks cover 228,528 comparisons of two consecutive segments.

[Check program](checks.py) · [Results](verification/checks.csv) · [Run record](verification/run.txt)
