# Proof guide to Addendum 260

The common namespace is `R2D.Addendum260`. The [full index](THEOREMS.md) links each named result to its declaration. The count of 82 includes supporting lemmas. All seven modules use Lean's standard library.

## §260.2 · What a coarse map requires

[Replacement](R2D/Replacement.lean) starts with elementary pairs `E x y` specified to preserve an identity. `Same E` is their equivalence closure. `least_equivalence` states its universal property. `stable_closure` proves that any reading constant on elementary pairs is constant along the generated chains. This is equality of answers, with no requirement of reversible physical dynamics.

A failure to generate a connecting chain matters only for the specified relation. To interpret that failure physically, the supplied replacements must be adequate for the question. The Lean proofs do not infer a physical law from a list of states.

## §260.3 · Complete readings

- `Replacement.Split` consists of two separated witnesses together covering the domain. `Split.code` uses classical decidability of connectedness. It is an existence construction, with no requirement that a lab instrument decide arbitrary reachability problems.
- `binary_criterion` characterizes a split by an onto Boolean reading whose equalities are exactly the generated relation. `Split.unique_bit` allows exchange of the names. `Split.stable_iff_factor` and `Split.unique_factor` give existence and uniqueness of the factorization for every stable observation.
- [Counts](R2D/Counts.lean) defines a representative list by coverage and pairwise separation. `length_two`, `count_iff_two` and `count_iff_binary` prove the count. No predetermined list length is used in the definition of a reading.

## §260.4 · A pair of crossed classifications

[Selection](R2D/Selection.lean) exhibits two balanced readings of four records, each having one pair that the other separates. `crossed` rules out either one as a function of the other. `same_distribution` verifies equality of answer multisets, and `no_count_rule` rules out a decision rule supplied only with the ordered class sizes and a proposed pair.

`no_canonical_bit` proves the obstruction for an arbitrary set containing three distinct elements. Invariance would require every involution to preserve agreement of readings. An exchange of two points breaks a chosen agreement. This argument concerns an unstructured set. A physical symmetry group can be smaller. `row_exact` and `one_test` show how a specified set of replacements selects a reading.

## §260.5 · A fresh local count

[Reset](R2D/Reset.lean) permits different types at different boundaries. The condition `Within f p b` states that every child realization maps to parent answer b. `changes_below` and `two_enclosures` give the nested equalities and the new distinction. `no_recovery` and `child_projects` establish the direction of factorization. `constant_refinement` gives a one-point child with no split.

[MainResult](R2D/MainResult.lean) combines the structural and numerical conclusions in `recursive_reset`. It proves equality for any function on natural counts, so substituting the natural logarithm preserves the equality by congruence. `Counts.one_bit` checks the exact base-two value at 2. Lean uses no floating-point estimates for logarithms. The nats convention and its real interpretation are supplied in the paper.

`initial_record_insufficient` sends both child representatives to one and the same parent record. `Counts.count_after_copies` conversely permits an arbitrary onto enlargement with unequal fiber sizes. Both tests distinguish the local count of classes from the number of records in a class.

## §260.6 · Complete records and projection

[Tree](R2D/Tree.lean) defines a finite plan by its stops and binary questions. A stop offers no next question and supplies one completed suffix. `prefix_free`, `word_count`, `leaves_eq_splits_add_one`, `leaves_le_pow` and `maximal_iff_all_words_length` are general results. `figure_words` orders the left branch first, so the four records occur as 00, 010, 011, 1. `four_versus_eight` compares plans of equal maximum depth. `Reset.copy_exact` proves that duplicating a bit preserves its equality relation.

`MainResult.Realization` equips each question with a local split and both compatible child maps. `records` constructs a joint description using a witness at each stop. `record_words`, `every_word_realized` and `projects` prove that the words all occur and recover the local answer at each node. These witnesses need not enumerate all of a physical system's microstates. `every_plan` gives a concrete mathematical realization of every finite plan.

## §260.7 · Exact fair weights

[Weights](R2D/Weights.lean) represents probabilities using integer numerators at common denominator 2^d. `fair_mass` proves the total, `unit_word` gives the exact dyadic identity, and `path_information` evaluates the self-information of each dyadic mass using exact base-two exponents. For the figure, `fair_numerators`, `fair_mean`, `figure_information` and `uniform_records` verify the values used in the two sampling examples. The expected information follows by applying Shannon's definition to those weights. No equiprobability of observed muscle states is assumed.

## Scope

Coarse-graining from a completed joint history is explicitly constructed. Enclosing priority is an R²D premise. The verified obstruction is to selecting a unique pairing from counts, and to recovering a nonconstant child reading from a fixed parent answer. The program does not reject models that supply their own physically motivated partition. The EPR and structural findings are sourced in the manuscript.
