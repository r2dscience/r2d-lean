# A guide to the proofs of Addendum 259

All declarations live under `R2D.Addendum259`. Names below omit this prefix. [THEOREMS.md](THEOREMS.md) links to every individual theorem. The 150 declarations include algebraic and enumeration lemmas.

## What survives a replacement?

[Basic](R2D/Basic.lean) records the two signs as Boolean digits. A false digit is positive. The order of the four positions is A, B, C, D. The update flips the second digit. The [enclosure module](R2D/Enclosure.lean) first allows an arbitrary domain with two binary readings that realize all addresses and jointly separate points. This assumption is strictly more informative than a list of class sizes. Row preservation and movement of every point are the two additional dynamical requirements.

| Manuscript | Lean declarations | Conclusion |
|---|---|---|
| 259.1 | `Enclosure.one_per_cell`, `forced`, `exists_unique_update`, `all_depths` | Every address occurs exactly once. The requirements select exactly one update on the original domain. |
| 259.2–3 | [Counts](R2D/Counts.lean) · `pairs`, `cells`, `independent`, `single_bit`, `joint_bits`, `compose`, `entropy` | Singleton intersections, uniform counts and the identity N = W · 2ᵇ. Evaluating any specified function of the class size at W = 2 is substitution. |
| 259.4 | `Enclosure.computation_iff`, `class_map_unique`, `no_singleton_rule` | Given a section of a reading, an induced map exists precisely when equality of answers is preserved. The singleton detector fails this condition. |
| 259.4–5 | [Frobenius](R2D/Frobenius.lean) · `FF.seventh_power`, `all_pairs`, `all_steps`, `read_all_steps` and [Bridge](R2D/Bridge.lean) · `joint_transport` | Explicit arithmetic on pairs of residues modulo 7 gives a field of 49 elements. The root encoding covers all ordered pairs, intertwines the updates and gives the sign histories for all natural times. |
| 259.6 | [LocalFactors](R2D/LocalFactors.lean) · `Local.signals`, `inverse_iff`, `observed_factors` and `Bridge.trace_from_returns` | Given the two character tables, the fixed-class counts minus one are their prime-power values at 7. Formal multiplication checks the reciprocal series in every degree. |
| 259.7 | `Bridge.quotient_remainder`, [Thresholds](R2D/Thresholds.lean) · `all_thresholds`, `within_class`, `inducedChart`, `chart_ranks` | The two binary digits are the remainder and quotient. The three possible coefficient tests show why chart congruence and chart transport imply the required flag action. |
| 259.7–8 | [Reference](R2D/Reference.lean) · `quarters`, `zero_cut_ranks`, `different_flags`, `both_fixed`, `third_distinct` | The two marginal ranks are halves and their meet is a quarter. The step preserves both partitions. The third pairing determines a third flag. |
| 259.8 | [Records](R2D/Records.lean) · `full_record`, `record_bit`, `paired`, `law`, `every_test`, `one_test`, `balanced_recovery` | The two complete records are paired by the permutation (C D) of starts. A single exchange (A C) separates the column and agreement flags. Single exchanges recover every balanced binary partition. |
| 259.8 | [MainResult](R2D/MainResult.lean) · `no_reconstruction`, `passive_and_active` | No function of the entire output from A reconstructs all three flags. The column and agreement detectors have identical laws for a uniform starting state. The relabeling test recovers class membership. |
| 259.9 | `Bridge.same_local`, `third_factor`, `five`, `other_prime` | The product character coincides with the second at every power of 7. At 5 their coefficients differ in degree one. The proof verifies both reciprocals in all degrees. |

## How to read the chart assumptions

- `Thresholds.Laws` gives chart congruence and relabeling on two binary coordinates with weights (−1, 0). Three threshold ranges suffice at these weights. `Thresholds.inducedChart` derives the specialized action on the three canonical partitions.
- `Reference.Signs` models the four joint sign masses in common integer units with positive total, fair marginals and independence. `Reference.ZeroCut` supplies the chart's identification of the two marginal ranks and the meet rank with those sign masses. The conclusions hold for any system satisfying these restricted hypotheses.
- `Reference.finiteCuts` gives an explicit finite witness to the restricted rank and transport assumptions. It uses relations on four positions. The use of centered independent Gaussians and the identification with the external reference definition are explained in the paper.
- `Counts.normalized` chooses the class containing A as the positive class. `Counts.norm_equiv` proves that this leaves the equivalence relation unchanged. The action on a flag concerns its entire partition, including permutations of whole classes.

## Scope

The formal system verifies arithmetic with the stated residue tables, finite counts and equalities of formal series. The classical identification of the quadratic characters with number fields, the real logarithm, the Gaussian law and the physical choice of a clock are external to these calculations. No result assumes or proves a global Langlands theorem or reconstructs an absolute shtuka from a partition. The link to the proposed construction is at the finite reference before tensor and spread. The manuscript cites the relevant revision of the external definitions.

The axiom audit checks each named proof against the standard Lean logical axioms `propext`, `Classical.choice` and `Quot.sound`. Assumptions passed as theorem arguments remain visible in theorem types. The Python examples sample finite lengths independently of the all-iterations Lean proofs.
