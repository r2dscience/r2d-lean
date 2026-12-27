# Addendum 214 · Proof index

[What Must Occur Together?](text/addendum-214-what-must-occur-together.md) · [Verification](verification/run.txt) · [Axiom report](verification/axioms.txt)

The namespace is R2D214. The elementary enumeration is in R2D214.Wholes. The following declarations connect the general arguments to the example.

| Manuscript | Lean declarations | Content |
|---|---|---|
| §§214.1–3 | [Wholes](R2D214/Wholes.lean) · native, fixed_rule, examples, actual. [Opening](R2D214/Opening.lean) · opening, opening_pair | The two sites, Q and its complementary cycle, and the four-return counts. |
| §§214.4–5 | [Records](R2D214/Records.lean) · AtMark, Fits, Partners, delta, drift | Each slot retains the prescribed beginning. A partner is a cyclic shift of the full bitwise complement. |
| Theorem 214.1 | [Wholes](R2D214/Wholes.lean) · flip_read, restrictions. [Cycles](R2D214/Cycles.lean) · forced, bounded, witnesses, any_value | Class 1 has four entries. Every permitted offset is available at each beginning. |
| §§214.6–7 | [Wholes](R2D214/Wholes.lean) · exhaustive, possible, counts, all_possibilities. [Cycles](R2D214/Cycles.lean) · by_start, no_duplicates, carried. [Results](R2D214/Results.lean) · carried_record | The catalogue counts, distinctness and the fixed ordered list of marks. |
| Theorem 214.2 | [Spectrum](R2D214/Spectrum.lean) · drift_spectrum, total_232, profile_injective, all_profiles. [Results](R2D214/Results.lean) · free_profiles | Exactly 465 triples, indexed by Fin 465. |
| Theorem 214.3 | [Cycles](R2D214/Cycles.lean) · certified, cut_check, available_partner, cancels. [Matching](R2D214/Matching.lean) · paired_exists, paired_sum. [Joint](R2D214/Joint.lean) · joint_pair, joint_fixed, uniform. [Results](R2D214/Results.lean) · paired_profiles | Existence and the unique triple. There are 928 visits to each joint state. |
| §214.10 | [Joint](R2D214/Joint.lean) · r_types, r_row, balance_without_pairing | Exact class counts with unequal middle-state counts. |
| Theorem 214.4 | [Matching](R2D214/Matching.lean) · complete_split, weave, free_extension, extend_half, separates_above_half, projection_iff. [Results](R2D214/Results.lean) · general_half, half_iff | Arbitrary selected places and permitted words. The completion retains all prescribed positions. |
| Corollary 214.1 | [Results](R2D214/Results.lean) · unavoidable, at_117, optimal | At 117, the all-positive choice forces at least two units of discrepancy. The upper bound applies to every rule enforcing the exact triple. |
| §§214.13–14 | [Results](R2D214/Results.lean) · positive_end, repeated_total, persistent. [Spectrum](R2D214/Spectrum.lean) · zero_iff | The ratio 8/3 persists under admitted repetition. The logarithmic comparison follows by algebra. |
| §§214.15–16 | [Order](R2D214/Order.lean) · s_exclusion, s_no_match, uniform_without_pairing | The S construction realizes four equal totals and forbids a pairing. |

## Explicit declarations

There are 85 explicit theorem declarations, including 10 private helpers. The nine modules also contain definitions and Lean-generated declarations.

### [Wholes](R2D214/Wholes.lean) · 12

`native`, `exhaustive`, `flip_read`, `possible`, `counts`, `marked`, `first_return`, `fixed_rule`, `examples`, `actual`, `restrictions`, `all_possibilities`

### [Cycles](R2D214/Cycles.lean) · 18

`all_states`, `catalogue_size`, `marks_size`, `by_start`, `carried`, `shift_perm`, `shift_size`, `forced`, `bounded`, `inverted`, `cancels`, `certified`, `cut_check`, `available_partner`, `witnesses`, `any_value`, `plus_one`, `no_duplicates`

### [Opening](R2D214/Opening.lean) · 2

`opening`, `opening_pair`

### [Matching](R2D214/Matching.lean) · 15

`perm_total` (private), `good_members` (private), `paired_sum`, `paired_drift`, `prepend_pair` (private), `paired_exists`, `complete_split` (private), `weave` (private), `slot_lengths`, `positive_choices`, `free_extension`, `extend_half`, `partial_bound`, `separates_above_half`, `projection_iff`

### [Spectrum](R2D214/Spectrum.lean) · 12

`drift_step` (private), `drift_spectrum`, `sum_concat` (private), `tally_concat`, `row_formula` (private), `total_formula`, `count_marks` (private), `fixed_formula` (private), `total_232`, `zero_iff`, `profile_injective`, `all_profiles`

### [Joint](R2D214/Joint.lean) · 8

`joint_pair`, `joint_fixed`, `paired_joint`, `visits_append`, `uniform`, `r_types`, `r_row`, `balance_without_pairing`

### [Order](R2D214/Order.lean) · 5

`s_types`, `s_exclusion`, `s_row`, `s_no_match`, `uniform_without_pairing`

### [Results](R2D214/Results.lean) · 13

`ordered_marks`, `carried_record`, `free_profiles`, `paired_profiles`, `free_everywhere`, `half_iff`, `unavoidable`, `at_117`, `optimal`, `general_half`, `positive_end`, `repeated_total`, `persistent`
