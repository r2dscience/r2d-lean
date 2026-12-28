# Addendum 221 · Correspondence between the manuscript and Lean

[Manuscript](text/addendum-221-why-three-dimensions.md) · [Source index](verification/theorems.csv) · [Dependencies](verification/axioms.txt) · [Reproduction](README.md#reproduction)

A change of correspondence can preserve every separately reported total. In the minimum binary comparison, two independent margins and one change at fixed margins give three independent distinctions. The enclosing count of compatible divisions supplies their geometry.

## Scope of verification

The project contains 79 public theorems and one private helper. The table follows the formal verification section of the manuscript. Each module name opens its source. The declaration links below open the corresponding theorem statements.

| Result | Source modules |
|:---|:---|
| Separation by two binary columns, the complete square and possible additional columns | [Basis](Basis.lean), [Square](Square.lean) |
| Inversion, signed changes, inner products, tetrahedral and transfer angles | [ContrastSpace](ContrastSpace.lean) |
| Groups of differences invariant under exchange and the bound on the number of classes | [Selection](Selection.lean) |
| Symmetry of quadratic comparisons and the fourth-power counterexample | [Reference](Reference.lean) |
| Paired completions, feasibility, parity, inversion and octahedral support | [Closure](Closure.lean) |

Independent integer checks cover all 65,808 nonempty subsets of the binary catalogues with one through four questions. In the 113 cases with $p=2$ and $c>0$, all four joint answers occur in a separating pair of questions. The half-maximum counts were checked at ten sizes. The rank argument, factorial counting, asymptotic estimates, limiting geometry and physical identification are developed in the text.

## Source declarations

### Basis

[`bit_injective`](Basis.lean#L28) · [`cancel_denominator`](Basis.lean#L31) · [`affine_factor`](Basis.lean#L36) · [`joint_injective`](Basis.lean#L47) · [`missing_column`](Basis.lean#L55) · [`checkerboard`](Basis.lean#L66)

[`full_square_iff`](Basis.lean#L80)

### Square

[`form`](Square.lean#L39) · [`opposite_supports`](Square.lean#L54) · [`full_union`](Square.lean#L61) · [`minimum_record`](Square.lean#L67) · [`minimal_example`](Square.lean#L74) · [`separate_totals`](Square.lean#L103)

[`change_of_count`](Square.lean#L107) · [`unchanged_iff`](Square.lean#L116) · [`binary_classification`](Square.lean#L123) · [`binary_unchanged_iff`](Square.lean#L135) · [`agreement_changes`](Square.lean#L139)

### ContrastSpace

[`recover`](ContrastSpace.lean#L40) · [`same_total_read`](ContrastSpace.lean#L48) · [`gram`](ContrastSpace.lean#L61) · [`square_identity`](ContrastSpace.lean#L69) · [`difference_read`](ContrastSpace.lean#L75) · [`fixed_total_distance`](ContrastSpace.lean#L82)

[`trade_total_read`](ContrastSpace.lean#L98) · [`trade_action`](ContrastSpace.lean#L103) · [`independent_trades`](ContrastSpace.lean#L109) · [`span_after_scaling`](ContrastSpace.lean#L123) · [`trade_gram`](ContrastSpace.lean#L129) · [`fixed_margins`](ContrastSpace.lean#L135)

[`only_correspondence`](ContrastSpace.lean#L143) · [`available`](ContrastSpace.lean#L159) · [`vertex_gram`](ContrastSpace.lean#L175) · [`orthogonal`](ContrastSpace.lean#L178) · [`midpoints`](ContrastSpace.lean#L185) · [`vertex_axis_projection`](ContrastSpace.lean#L196)

[`edge_projections`](ContrastSpace.lean#L204) · [`isolate`](ContrastSpace.lean#L228)

**Private helper**

[`sq`](ContrastSpace.lean#L66)

### Selection

[`isolate`](Selection.lean#L40) · [`axis`](Selection.lean#L47) · [`multiples`](Selection.lean#L63) · [`grid_of_axis`](Selection.lean#L79) · [`full_grid`](Selection.lean#L87) · [`dichotomy`](Selection.lean#L92)

[`residue`](Selection.lean#L127) · [`representative`](Selection.lean#L134) · [`collision`](Selection.lean#L142) · [`finite_image`](Selection.lean#L152) · [`separated_or_bounded`](Selection.lean#L163)

### Reference

[`symmetric_tests`](Reference.lean#L47) · [`tests_scalar`](Reference.lean#L50) · [`scalar_form`](Reference.lean#L56) · [`scalar_symmetric`](Reference.lean#L61) · [`tests_iff_scalar`](Reference.lean#L68) · [`tests_iff_symmetric`](Reference.lean#L72)

[`quadratic_form`](Reference.lean#L76) · [`quadratic_exchange_345`](Reference.lean#L81) · [`quartic_symmetric`](Reference.lean#L89) · [`quartic_fails_exchange`](Reference.lean#L93) · [`quartic_not_quadratic`](Reference.lean#L97)

### Closure

[`test_iff`](Closure.lean#L38) · [`completes`](Closure.lean#L45) · [`unique`](Closure.lean#L49) · [`combined`](Closure.lean#L54) · [`totals`](Closure.lean#L60) · [`nonnegative_iff`](Closure.lean#L66)

[`feasible_iff`](Closure.lean#L72) · [`common_addition`](Closure.lean#L84) · [`reversal`](Closure.lean#L89) · [`compose`](Closure.lean#L94) · [`twice`](Closure.lean#L111) · [`parity`](Closure.lean#L116)

[`inverse`](Closure.lean#L121) · [`recover_iff`](Closure.lean#L127) · [`unique_record_iff`](Closure.lean#L133) · [`octahedron`](Closure.lean#L154) · [`total_difference`](Closure.lean#L159) · [`budget_iff`](Closure.lean#L165)

[`full_domain`](Closure.lean#L173)

## Independent checks

Finite enumeration covers all 65,808 nonempty binary catalogues on one through four questions. The rank argument and limiting geometry are developed in the manuscript.

[Check program](checks.py) · [Results](verification/counts.csv) · [Run record](verification/run.txt)
