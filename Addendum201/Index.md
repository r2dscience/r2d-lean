# Addendum 201 · Theorem index

Numbers 201.1–201.5 here refer to the five theorems. Section numbers identify their locations in the manuscript. Each short declaration name below begins with `R2D201.` in the source.

## 201.1 · Sharp bound on compatible pair counts

Section 201.2, equations (201.2)–(201.5). See [Conflict](R2D201/Conflict.lean) and [Attainment](R2D201/Attainment.lean).

- `Conflict.sharp_bound` shows that some proposed answer fails at least once per n native possibilities on average. `Conflict.sharp_fraction` gives the bound on a common rational success fraction.
- `Conflict.saturation` gives a connected graph of degree two on all n marks, n pairs, one exception per native possibility, equal multiplicity at each pair, full coverage and uniqueness of the relative reading at a fixed fault pattern.
- `Conflict.attainment` constructs an equality case at each n ≥ 3.

Inputs are a finite table of distinct unordered nonloop pairs, an inconsistent family of proposed binary answers, at least three marks, and, for the fraction and equality statements, a nonempty population. Repeated native readings are allowed. Lean uses a minimal inconsistent subfamily and arithmetic in ℤ/2ℤ. The manuscript uses the product around a cycle. Both proofs obtain the cycle at equality without an input order.

## 201.2 · Elementary redistribution

Section 201.3, equation (201.6). See [Conflict](R2D201/Conflict.lean), [Redistribution](R2D201/Redistribution.lean) and [Readings](R2D201/Readings.lean).

- `Conflict.admitted_iff` characterizes the relative readings at equality. `Conflict.elementary`, `hide_iff`, `hidden_pair` and `two_neighbors` identify the possible flips and the two distinct neighbors.
- `Redistribution.hidden_iff` and `allowed_flip_iff` give the indexed-cycle formulation.
- `Readings.pair_cost` counts all changed unordered pair answers as h(n − h). `Readings.minimum` gives the equality cases h = 1 and n − h = 1 for 0 < h < n.

The physical reading of an occupied place is specified separately. These results use the exceptional pair as the retained distinction.

## 201.3 · Complete reversal and circulation

Sections 201.4–201.5, equations (201.7)–(201.10). See [Transport](R2D201/Transport.lean).

- `Transport.Trace` records a composable ordered list of signed crossings. `balance` proves the endpoint identity and `current_offset` describes the ambiguity shared by all cuts.
- `constant_current`, `color_parity`, `reversal_iff` and `complete_reversal_forces_circulation` give the common signed count and the oddness criterion at return.
- `visits_formula`, `length_formula`, `every_place_visited`, `length_lower`, `shortest_reversal` and `shortest_exists` establish Corollary 201.3.1, including attainment in each orientation.

The cycle is now indexed by a successor permutation with one orbit. The direction is a reporting convention. A complete reversal is an endpoint condition on the record. The proof does not assume a common current, a shortest record or an irreversible direction.

## 201.4 · Occupancy and circulation under replacement

Section 201.6, equations (201.11)–(201.12). See [FirstHit](R2D201/FirstHit.lean) and [Transport](R2D201/Transport.lean). The namespace is `Transport.Contraction`.

- `of_selection` constructs the induced successor and arcs from any nonempty finite injective choice of retained cuts. The manuscript keeps at least three marks for a simple cycle of distinct pairs.
- `endpoint_product`, `single_exception`, `target_product` and `inherited_multiplicity` compute the coarse sign, exceptional location and sum of inherited weights.
- `trace_project`, `current_project`, `shortest_project`, `two_departure_counts` and `total_width` compare fine and visible departures and preserve the signed count at every retained cut.
- `project_project` and `inherited_inherited` treat successive changes of boundary.

## 201.5 · Recognition from the pair counts

Sections 201.7–201.10, equations (201.13)–(201.21). See [Recognition](R2D201/Recognition.lean), [Inverse](R2D201/Inverse.lean), [Triples](R2D201/Triples.lean) and [Chain](R2D201/Chain.lean).

- `Recognition.three_tests` proves both equivalences. Its predicates are `Single`, `CountTest` on H alone, and `InverseTest`. All use a common finite nonempty family of joint sign readings on at least three marks with positive rational weights. Signs satisfy x² = 1.
- `Inverse.table_from_pairs` computes H from differences. `Inverse.triple_weight` gives (201.14). The private lemma `Recognition.counts_iff` uses positivity to identify a zero count with a missing joint answer. Repeated indices automatically omit a pattern.
- `Inverse.inverse_recovery` and `inverse_converse` prove recovery in both directions. `balanced_iff` identifies the nonzero off-diagonal pairs and absolute row sums. The functions `target` and `weight` implement (201.16). Orientation and choice of starting point do not enter the recovered unordered edge weights.
- `Inverse.triple_missing` gives the forward triple test. For the converse, `Triples.row_bound`, `row_lower`, `indispensable`, `strict_support` and `nested_support` lead to `Chain.chain_cycle` and `Recognition.from_triples`. Lean orders normalized supports by inclusion. Section 201.9 gives an independent argument by deleting marks and labeling edges.

The input is a table known to arise from joint readings. Arbitrary numerical arrays need an independent realizability check. The nine-mark example (201.22) is checked by the Python enumeration.

## Additional statements

`Readings.determined_iff` formalizes the observation criterion in (201.23). Equation (201.24) states the conditional physical relation from Part I. It is outside the five counting theorems. Each theorem has its own hypotheses. The formalization presents the counting results separately and uses a chosen cyclic indexing when comparing ordered records.

## All public declarations

The entries below link to the modules checked by [Audit.lean](Audit.lean).

### [Conflict.lean](R2D201/Conflict.lean) · 10

- `R2D201.Conflict.sharp_bound`
- `R2D201.Conflict.saturation`
- `R2D201.Conflict.card_star`
- `R2D201.Conflict.fault_flip`
- `R2D201.Conflict.admitted_iff`
- `R2D201.Conflict.elementary`
- `R2D201.Conflict.hide_iff`
- `R2D201.Conflict.hidden_pair`
- `R2D201.Conflict.two_neighbors`
- `R2D201.Conflict.sharp_fraction`


### [Attainment.lean](R2D201/Attainment.lean) · 4

- `R2D201.Conflict.chain_conflict`
- `R2D201.Conflict.chain_location`
- `R2D201.Conflict.chain_count`
- `R2D201.Conflict.attainment`


### [Redistribution.lean](R2D201/Redistribution.lean) · 6

- `R2D201.Redistribution.flip_fails`
- `R2D201.Redistribution.hidden_endpoints`
- `R2D201.Redistribution.flip_transfers`
- `R2D201.Redistribution.same_place`
- `R2D201.Redistribution.hidden_iff`
- `R2D201.Redistribution.allowed_flip_iff`


### [Transport.lean](R2D201/Transport.lean) · 39

- `R2D201.Transport.current_cons`
- `R2D201.Transport.balance`
- `R2D201.Transport.constant_of_successor`
- `R2D201.Transport.constant_current`
- `R2D201.Transport.current_offset`
- `R2D201.Transport.color_parity`
- `R2D201.Transport.reversal_iff`
- `R2D201.Transport.complete_reversal_forces_circulation`
- `R2D201.Transport.visits_formula`
- `R2D201.Transport.cut_total`
- `R2D201.Transport.every_place_visited`
- `R2D201.Transport.record_length`
- `R2D201.Transport.length_formula`
- `R2D201.Transport.length_lower`
- `R2D201.Transport.shortest_no_pairs`
- `R2D201.Transport.shortest_reversal`
- `R2D201.Transport.Contraction.point_onto`
- `R2D201.Transport.Contraction.cut_injective`
- `R2D201.Transport.Contraction.trace_project`
- `R2D201.Transport.Contraction.tally_project`
- `R2D201.Transport.Contraction.current_project`
- `R2D201.Transport.Contraction.reversal_project`
- `R2D201.Transport.Contraction.inherited_unit`
- `R2D201.Transport.Contraction.width_pos`
- `R2D201.Transport.Contraction.inherited_total`
- `R2D201.Transport.Contraction.total_width`
- `R2D201.Transport.Contraction.two_departure_counts`
- `R2D201.Transport.Contraction.inherited_multiplicity`
- `R2D201.Transport.Contraction.target_product`
- `R2D201.Transport.Contraction.endpoint_product`
- `R2D201.Transport.Contraction.exceptional_factor`
- `R2D201.Transport.Contraction.single_exception`
- `R2D201.Transport.Contraction.projected_connected`
- `R2D201.Transport.Contraction.shortest_project`
- `R2D201.Transport.Contraction.project_project`
- `R2D201.Transport.Contraction.inherited_inherited`
- `R2D201.Transport.returns_at_card`
- `R2D201.Transport.straight_trace`
- `R2D201.Transport.shortest_exists`


### [FirstHit.lean](R2D201/FirstHit.lean) · 1

- `R2D201.Transport.Contraction.of_selection`


### [Inverse.lean](R2D201/Inverse.lean) · 36

- `R2D201.Inverse.table_apply`
- `R2D201.Inverse.table_diag`
- `R2D201.Inverse.table_symm`
- `R2D201.Inverse.table_transform`
- `R2D201.Inverse.table_from_pairs`
- `R2D201.Inverse.incidence_mul`
- `R2D201.Inverse.square_incidence`
- `R2D201.Inverse.table_mass`
- `R2D201.Inverse.table_diagonal_of_unique`
- `R2D201.Inverse.sandwich`
- `R2D201.Inverse.response_apply`
- `R2D201.Inverse.response_forward`
- `R2D201.Inverse.response_diagonal`
- `R2D201.Inverse.response_zero`
- `R2D201.Inverse.response_symmetric`
- `R2D201.Inverse.response_abs`
- `R2D201.Inverse.response_balanced`
- `R2D201.Inverse.target_sq`
- `R2D201.Inverse.weight_pos`
- `R2D201.Inverse.response_of_balanced`
- `R2D201.Inverse.read_response`
- `R2D201.Inverse.inverse_sign`
- `R2D201.Inverse.some_failure`
- `R2D201.Inverse.inverse_diagonal`
- `R2D201.Inverse.saturated_unique`
- `R2D201.Inverse.negative_product`
- `R2D201.Inverse.inverse_recovery`
- `R2D201.Inverse.inverse_converse`
- `R2D201.Inverse.signed_cycle_iff`
- `R2D201.Inverse.prefixSign_square`
- `R2D201.Inverse.propagate`
- `R2D201.Inverse.before_first`
- `R2D201.Inverse.arc_exclusion`
- `R2D201.Inverse.triple_missing`
- `R2D201.Inverse.balanced_iff`
- `R2D201.Inverse.triple_weight`


### [Triples.lean](R2D201/Triples.lean) · 17

- `R2D201.Triples.sign_dichotomy`
- `R2D201.Triples.rel_sq`
- `R2D201.Triples.profile_value`
- `R2D201.Triples.agree`
- `R2D201.Triples.one_split`
- `R2D201.Triples.insertion_bound`
- `R2D201.Triples.row_bound`
- `R2D201.Triples.row_lower`
- `R2D201.Triples.profile_inter`
- `R2D201.Triples.indispensable`
- `R2D201.Triples.support_mem`
- `R2D201.Triples.off_support`
- `R2D201.Triples.support_full`
- `R2D201.Triples.relative_mul`
- `R2D201.Triples.support_relation`
- `R2D201.Triples.strict_support`
- `R2D201.Triples.nested_support`


### [Chain.lean](R2D201/Chain.lean) · 1

- `R2D201.Chain.chain_cycle`


### [Recognition.lean](R2D201/Recognition.lean) · 6

- `R2D201.Recognition.fail_rel`
- `R2D201.Recognition.fault_iff`
- `R2D201.Recognition.from_triples`
- `R2D201.Recognition.single_iff_triples`
- `R2D201.Recognition.single_iff_inverse`
- `R2D201.Recognition.three_tests`


### [Readings.lean](R2D201/Readings.lean) · 3

- `R2D201.Readings.pair_cost`
- `R2D201.Readings.minimum`
- `R2D201.Readings.determined_iff`
