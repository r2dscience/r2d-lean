# Lean theorem index

[Proof guide](PROOFS.md) · [Statements](verification/statements.log) · [Axiom audit](verification/axioms.log)

152 public declarations, including supporting lemmas and coefficient certificates. The recurrence in A264 also serves Addendum 265.

## 264 · Interaction in a compatible count

### A264 · 23 declarations

- [R2D.A264.recover_correct](R2D/A264.lean#L31)
- [R2D.A264.sufficient_iff](R2D/A264.lean#L48)
- [R2D.A264.profile_after_steps](R2D/A264.lean#L59)
- [R2D.A264.comparison_at_anchor](R2D/A264.lean#L73)
- [R2D.A264.choices_rule](R2D/A264.lean#L100)
- [R2D.A264.W_power](R2D/A264.lean#L120)
- [R2D.A264.group_open](R2D/A264.lean#L141)
- [R2D.A264.group_exponent](R2D/A264.lean#L174)
- [R2D.A264.exponent_balance](R2D/A264.lean#L185)
- [R2D.A264.cross_power](R2D/A264.lean#L206)
- [R2D.A264.PowerRule.rescale](R2D/A264.lean#L212)
- [R2D.A264.PowerRule.detect](R2D/A264.lean#L223)
- [R2D.A264.interaction_iff](R2D/A264.lean#L244)
- [R2D.A264.some_background_iff](R2D/A264.lean#L258)
- [R2D.A264.peer_test_rule](R2D/A264.lean#L291)
- [R2D.A264.admits_iff_peer_test](R2D/A264.lean#L294)
- [R2D.A264.shared_example](R2D/A264.lean#L302)
- [R2D.A264.separate_example](R2D/A264.lean#L306)
- [R2D.A264.three_site_example](R2D/A264.lean#L310)
- [R2D.A264.same_total_cancel](R2D/A264.lean#L321)
- [R2D.A264.adjacent_totals](R2D/A264.lean#L328)
- [R2D.A264.geometric_residual](R2D/A264.lean#L345)
- [R2D.A264.symmetric_residual](R2D/A264.lean#L360)

### Support · 5 declarations

- [R2D.Support.necessary](R2D/Support.lean#L16)
- [R2D.Support.sufficient](R2D/Support.lean#L24)
- [R2D.Support.minimal_iff](R2D/Support.lean#L61)
- [R2D.Support.reciprocal](R2D/Support.lean#L69)
- [R2D.Support.hidden_reading](R2D/Support.lean#L73)

### Inversion · 6 declarations

- [R2D.Inversion.mobius_add](R2D/Inversion.lean#L41)
- [R2D.Inversion.zeta_sub](R2D/Inversion.lean#L50)
- [R2D.Inversion.mobius_zeta](R2D/Inversion.lean#L59)
- [R2D.Inversion.zeta_mobius](R2D/Inversion.lean#L69)
- [R2D.Inversion.recover](R2D/Inversion.lean#L81)
- [R2D.Inversion.realizable_iff](R2D/Inversion.lean#L88)

## 265 · The Ising form

### A265 · 38 declarations

- [R2D.A265.Ratio.Same.refl](R2D/A265.lean#L35)
- [R2D.A265.Ratio.Same.symm](R2D/A265.lean#L37)
- [R2D.A265.Ratio.Same.trans](R2D/A265.lean#L39)
- [R2D.A265.Ratio.Same.mul](R2D/A265.lean#L49)
- [R2D.A265.Ratio.unit_left](R2D/A265.lean#L58)
- [R2D.A265.Ratio.unit_right](R2D/A265.lean#L61)
- [R2D.A265.Count.cross_symm](R2D/A265.lean#L105)
- [R2D.A265.Count.cross_nonedge](R2D/A265.lean#L110)
- [R2D.A265.Count.cross_drop](R2D/A265.lean#L117)
- [R2D.A265.Count.edge_constant](R2D/A265.lean#L137)
- [R2D.A265.Count.all_cross](R2D/A265.lean#L160)
- [R2D.A265.Count.gain_formula](R2D/A265.lean#L185)
- [R2D.A265.Count.factorization](R2D/A265.lean#L202)
- [R2D.A265.Count.uniform_sites](R2D/A265.lean#L226)
- [R2D.A265.Count.uniform_links](R2D/A265.lean#L234)
- [R2D.A265.Count.uniform_bonds](R2D/A265.lean#L249)
- [R2D.A265.Count.uniform_factorization](R2D/A265.lean#L259)
- [R2D.A265.degree_append](R2D/A265.lean#L279)
- [R2D.A265.crossings_cons](R2D/A265.lean#L286)
- [R2D.A265.total_internal](R2D/A265.lean#L294)
- [R2D.A265.crossings_append](R2D/A265.lean#L303)
- [R2D.A265.internal_append](R2D/A265.lean#L311)
- [R2D.A265.regular_sum](R2D/A265.lean#L319)
- [R2D.A265.six_incidence](R2D/A265.lean#L331)
- [R2D.A265.half_boundary](R2D/A265.lean#L336)
- [R2D.A265.boundary_change](R2D/A265.lean#L346)
- [R2D.A265.cubic_weight](R2D/A265.lean#L357)
- [R2D.A265.spin_coefficients](R2D/A265.lean#L381)
- [R2D.A265.Ratio.Same.cancel](R2D/A265.lean#L390)
- [R2D.A265.Count.Uniform.gain](R2D/A265.lean#L411)
- [R2D.A265.Count.Uniform.locality](R2D/A265.lean#L422)
- [R2D.A265.Count.Uniform.site](R2D/A265.lean#L428)
- [R2D.A265.Count.Uniform.edge](R2D/A265.lean#L433)
- [R2D.A265.Count.uniform_iff](R2D/A265.lean#L449)
- [R2D.A265.Count.Uniform.cross_all](R2D/A265.lean#L466)
- [R2D.A265.Count.Factorized.gain_formula](R2D/A265.lean#L479)
- [R2D.A265.Count.Factorized.cross_all](R2D/A265.lean#L491)
- [R2D.A265.Count.factorized_iff](R2D/A265.lean#L505)

### Exchange · 5 declarations

- [R2D.Exchange.path_invariant](R2D/Exchange.lean#L39)
- [R2D.Exchange.fixed_total](R2D/Exchange.lean#L50)
- [R2D.Exchange.agree_iff](R2D/Exchange.lean#L62)
- [R2D.Exchange.common_scale](R2D/Exchange.lean#L75)
- [R2D.Exchange.fixed_total_integer](R2D/Exchange.lean#L106)

### Energy · 6 declarations

- [R2D.A265.LogScale.idempotent_zero](R2D/Energy.lean#L39)
- [R2D.A265.LogScale.times_zero](R2D/Energy.lean#L45)
- [R2D.A265.LogScale.log_one](R2D/Energy.lean#L49)
- [R2D.A265.LogScale.log_power](R2D/Energy.lean#L55)
- [R2D.A265.LogScale.collect](R2D/Energy.lean#L66)
- [R2D.A265.LogScale.ising](R2D/Energy.lean#L80)

## 266 · Arithmetic and pressure

### Filter · 16 declarations

- [R2D.Filter.mismatch_bound](R2D/Filter.lean#L17)
- [R2D.Filter.mismatch_eq_zero](R2D/Filter.lean#L23)
- [R2D.Filter.filter_large](R2D/Filter.lean#L45)
- [R2D.Filter.false_positive](R2D/Filter.lean#L58)
- [R2D.Filter.exact_modulus_iff](R2D/Filter.lean#L74)
- [R2D.Filter.least_seven](R2D/Filter.lean#L86)
- [R2D.Filter.euler_on_range](R2D/Filter.lean#L98)
- [R2D.Filter.euler_filter](R2D/Filter.lean#L107)
- [R2D.Filter.passAll_iff](R2D/Filter.lean#L127)
- [R2D.Filter.unique_survivor](R2D/Filter.lean#L167)
- [R2D.Filter.partition_collapse](R2D/Filter.lean#L179)
- [R2D.Filter.slot_joined](R2D/Filter.lean#L197)
- [R2D.Filter.bond_partition](R2D/Filter.lean#L215)
- [R2D.Filter.telescope](R2D/Filter.lean#L260)
- [R2D.Filter.phase_sum](R2D/Filter.lean#L272)
- [R2D.Filter.seven_phase_gluing](R2D/Filter.lean#L300)

### Division · 6 declarations

- [R2D.Division.eval_cons](R2D/Division.lean#L17)
- [R2D.Division.quotient_length](R2D/Division.lean#L27)
- [R2D.Division.divide_once](R2D/Division.lean#L45)
- [R2D.Division.expansion](R2D/Division.lean#L64)
- [R2D.Division.remove_factors](R2D/Division.lean#L78)
- [R2D.Division.pressure_division](R2D/Division.lean#L98)

### Arithmetic · 7 declarations

- [R2D.Arithmetic.eval_minus](R2D/Arithmetic.lean#L25)
- [R2D.Arithmetic.eval_scale](R2D/Arithmetic.lean#L38)
- [R2D.Arithmetic.eval_clear](R2D/Arithmetic.lean#L46)
- [R2D.Arithmetic.eval_transformAux](R2D/Arithmetic.lean#L76)
- [R2D.Arithmetic.certified](R2D/Arithmetic.lean#L86)
- [R2D.Arithmetic.length_minus](R2D/Arithmetic.lean#L97)
- [R2D.Arithmetic.length_clear](R2D/Arithmetic.lean#L104)

### Rows · 24 declarations

- [R2D.Rows.row1](R2D/Rows.lean#L24)
- [R2D.Rows.size1](R2D/Rows.lean#L25)
- [R2D.Rows.row2](R2D/Rows.lean#L28)
- [R2D.Rows.size2](R2D/Rows.lean#L29)
- [R2D.Rows.row3](R2D/Rows.lean#L32)
- [R2D.Rows.size3](R2D/Rows.lean#L33)
- [R2D.Rows.row4](R2D/Rows.lean#L36)
- [R2D.Rows.size4](R2D/Rows.lean#L37)
- [R2D.Rows.row5](R2D/Rows.lean#L40)
- [R2D.Rows.size5](R2D/Rows.lean#L41)
- [R2D.Rows.row6](R2D/Rows.lean#L44)
- [R2D.Rows.size6](R2D/Rows.lean#L45)
- [R2D.Rows.row7](R2D/Rows.lean#L48)
- [R2D.Rows.size7](R2D/Rows.lean#L49)
- [R2D.Rows.row8](R2D/Rows.lean#L52)
- [R2D.Rows.size8](R2D/Rows.lean#L53)
- [R2D.Rows.row9](R2D/Rows.lean#L56)
- [R2D.Rows.size9](R2D/Rows.lean#L57)
- [R2D.Rows.row10](R2D/Rows.lean#L60)
- [R2D.Rows.size10](R2D/Rows.lean#L61)
- [R2D.Rows.row11](R2D/Rows.lean#L64)
- [R2D.Rows.size11](R2D/Rows.lean#L65)
- [R2D.Rows.row12](R2D/Rows.lean#L68)
- [R2D.Rows.size12](R2D/Rows.lean#L69)

### Moment · 6 declarations

- [R2D.Moment.step](R2D/Moment.lean#L13)
- [R2D.Moment.pointwise](R2D/Moment.lean#L26)
- [R2D.Moment.exists_scale](R2D/Moment.lean#L46)
- [R2D.Moment.term_bound](R2D/Moment.lean#L74)
- [R2D.Moment.sum_bound](R2D/Moment.lean#L87)
- [R2D.Moment.moment_bound](R2D/Moment.lean#L103)

### Tail · 7 declarations

- [R2D.Tail.integer_gap](R2D/Tail.lean#L38)
- [R2D.Tail.clear_root_square](R2D/Tail.lean#L55)
- [R2D.Tail.compare_roots](R2D/Tail.lean#L66)
- [R2D.Tail.root_decreases](R2D/Tail.lean#L75)
- [R2D.Tail.one_step](R2D/Tail.lean#L83)
- [R2D.Tail.power_le](R2D/Tail.lean#L104)
- [R2D.Tail.finite_tail](R2D/Tail.lean#L122)

### Limit · 3 declarations

- [R2D.Limit.compare](R2D/Limit.lean#L39)
- [R2D.Limit.bounded_limit](R2D/Limit.lean#L47)
- [R2D.Limit.pressure_limit](R2D/Limit.lean#L56)
