# Addendum 204 · Proof index

**When Can the Ones Be Replaced Separately?**  
Josh E. Baker · December 24, 2026 · Revised December 25, 2026

Use [the manuscript](text/addendum-204-when-can-the-ones-be-replaced-separately.md) for the enclosing comparison, [Tests.lean](Tests.lean) for concrete applications and [Audit.lean](Audit.lean) for the complete list of qualified theorem names. All namespaces begin with `R2D204`. The count of declarations includes helper results.

## Counting theorems

| Manuscript | Lean source and main entry points | Scope |
|:---|:---|:---|
| 204.1 | [Pairs](R2D204/Pairs.lean) · `balance`, `exact_iff`, `balanced_defects`, `equal_totals_can_fail` | All finite maps into a product, with decidable equality of output labels. Empty fibers and entries beyond the first are counted separately. |
| 204.2 | [Product](R2D204/Product.lean) · `test_iff_product`, `IsProduct.combine`, `IsProduct.unique` | An arbitrary group and two readings with a common zero precisely at the identity. The zero sets become subgroups. The two one-sided tests are jointly equivalent to the count-preserving direct product. |
| 204.2.1 | [Product](R2D204/Product.lean) · `IsProduct.later` and [Continuation](R2D204/Continuation.lean) · `Pass.all_continuations` | Every later count survives, including in a context with an arbitrary change to each side of the mark. |
| 204.3 | [Cancellation](R2D204/Cancellation.lean) · `cancel_iff_reassembles`, `Reassembles.pairs_cover`, `Reassembles.card` | Repeatable complementary maps with exact joint zero. Tests of both differences of equal outputs characterize multiplicative projections and unique mixed-pair recovery. |
| 204.5 | [Quadratic](R2D204/Quadratic.lean) · `both_quadratic`, `recover_pairing`, `parallelogram` | Two additive abelian groups. The hypotheses are the count identity, coverage of the two coordinates, surjectivity of both graph maps, vanishing at zero and the two specified return laws. |
| 204.6 | [Contraction](R2D204/Contraction.lean) · `exact_steps_iff`, `exact_halvings_iff`, `infinite_of_retention`, `not_commute` | The divisibility equivalence is arithmetic for coprime numerator and denominator. The geometric decrease and noncommutation results use a positive initial count and a strict contraction. |

### Two checks on the hypotheses

[Shell](R2D204/Shell.lean) uses three real coordinates with addition written multiplicatively. The counterexample is proved for the third axis. See `mass_compact`, `counts_continuous`, `separate_counts`, `direction_unit`, `direction_onto`, `direction_continuous`, `axial_cap` and `no_pure_substitute`. The zero of this additive comparison is written as the group identity.

[Example](R2D204/Example.lean) uses two complex marks under addition. The results `axes_pass` and `diagonals_pass` supply witnesses for every mark and every continuation. The two tests have one total and disjoint poles. [Marks](R2D204/Marks.lean) proves the conservation and relative reversal identities and evaluates the six-count example exactly.

## Conditional representation theorem 204.4

The new proof starts with a distinction between complete readings. A pair of different marks alone would not suffice. The [two reports](R2D204/Distinction.lean) record the total and the two projected differences. For any nonparallel references in the chosen frame, `equal_or_reflected` and `opposite` force unequal readings with those reports to have opposite nonzero third differences. The theorem `third_separates` checks the perpendicular comparison.

The main entry point is [OneMore.four_way](R2D204/OneMore.lean). Its domain is two copies of an arbitrary finite-dimensional real inner product space. It takes (204.26), the shell equation and continuity of the remaining difference as inputs. It proves that one unresolved report, both signs, the Hopf form and all directions are equivalent. It also proves the equivalence with coverage at unit total. The theorem `one_more` starts with the oblique comparison before solving for the dot product and explicitly concludes dimension two, the Hopf form and unit coverage.

The earlier construction of the real comparison coordinates still joins separately checked steps in the manuscript. The table identifies the inputs used at each stage.

| Section | Checked results | Where the written construction enters |
|:---|:---|:---|
| 204.7 | [Shell](R2D204/Shell.lean) · `cap_transverse`, `two_axes_commute`. [Contraction](R2D204/Contraction.lean) · `continuous_projections`. | From the two successful tests choose the closed factors and the count-preserving product equivalences in additive notation. |
| 204.8 | [Contraction](R2D204/Contraction.lean) · `two_retentions`, `onto_of_residual`, `cross_homeomorph`. | Instantiate the scaling, splitting and compactness hypotheses for each pair of factors. Use the four isomorphisms to construct the two graphs. |
| 204.9 | [Quadratic](R2D204/Quadratic.lean) · `both_quadratic`. | Identify the total-count identity and the return maps in the graph coordinates. |
| 204.10 | [Gram](R2D204/Gram.lean) · `gram_nonneg`, `gram_of_counts`. [Embedding](R2D204/Embedding.lean) · `return_scalar`, `all_scales`, `finite_realImage`, `markEquiv`. | Lean uses the coordinates of a mark against all other marks. The text uses the equivalent span modulo null vectors, shows inverse continuity and identifies the orthogonal real decompositions. |
| 204.11 | [Angle](R2D204/Angle.lean) · `tilted_counts`, `recover_dot`, `remaining_square`. | Choose a common real coordinate space, align the axes and derive the projection formulas that supply the scalar identities. |
| 204.12 | [High](R2D204/High.lean) · `independent_pairs_preconnected`, `dimension_two`. [Regions](R2D204/Regions.lean) · `positive`, `negative`. [Orientation](R2D204/Orientation.lean) · `global_orientation`. | Starting with (204.27), Lean derives dimension two and proves the connectedness statements. |
| 204.12–13 | [ToPlane](R2D204/ToPlane.lean) · `gram_square`, `hopf_of_two_sides`. [Bridge](R2D204/Bridge.lean) · `hopf_of_both_signs`, `covers_of_hopf`, `mirror_six`. | A real linear isometry identifies the factors with the same complex plane. Either orientation covers the sphere. |
| 204.13 | [Marks](R2D204/Marks.lean) · `as_hopf`, `one_common_rotation`. [Equator](R2D204/Equator.lean) · `both_unit`, `both_project`, `unique_transition`, `transition_is_identity`. | The text constructs the two local sections off the poles, identifies the circle bundle and interprets the identity on the equator as winding once. |

[Hopf195](R2D204/Hopf195.lean) is a namespaced copy of the six earlier results on continuity, normalization, common rotation, fibers and coverage from Addendum 195. It is included so the project builds independently of the earlier repository layout. Its six declarations are excluded from the new total.

## Reading a failed hypothesis

In the three-coordinate example a pure plus substitute for the negative pole would have to be zero. Adding the positive pole distinguishes these two marks. Thus the sphere and its cap counts alone leave the replacement test open. In the two-plane example the test succeeds for both axes. This difference is why §204.7 states the permission explicitly.


[Folding](R2D204/Folding.lean) proves preservation of both in-plane reports and of the shell equation under absolute value of the third difference. The theorem `both_pass_without_distinction` checks both replacement tests and the absence of an unresolved report in the folded two-plane model. The same fold works in the higher dimensions described in §204.13.
