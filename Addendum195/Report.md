# What Does the Hopf Fibration Count?

**Addendum 195 · A guide to the Lean proofs**  
Josh E. Baker · 23 December 2026 · Published proof companion

[Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html) · [Manuscript](text/addendum-195-what-does-the-hopf-fibration-count.md) · [Theorem index with line numbers](Index.md) · [Verification](Verification.txt) · [Instructions](README.md)

## Where to start

The main question is whether a record can supply a fixed number of readings continuously, even if the individual readings exchange places. Theorem 195.4 permits any positive size $r$ satisfying $k\mid r\ell$. Here $k$ measures the change of the input label around the equator and $\ell$ measures the change required of each output label.

For the lower bound start with `degree_from_collection` in [Multiplicity.lean](R2D195/Multiplicity.lean). For existence read `regular_collection` in [Roots.lean](R2D195/Roots.lean). The theorem `carries_iff` brings the two proofs together. All names below belong to the namespace `R2D195`.

## The finite comparison

| Manuscript | Formal result |
| --- | --- |
| §195.1, lemma | `delay_test`, `unique_delay` and `same_tests` identify the delay from all the agreement tests. `shift_invariant` and `same_offset` characterize equality by a common translation. |
| §§195.1–2, counts | `pair_count` counts pairs above one delay. `substitution_count` counts ordered replacements by different pairs with the same delay. |
| Theorem 195.1 | `compose`, `common_reference` and `recover_table` determine all delays from one row. `tableEquiv` and `table_count` count coherent tables. `same_profile` and `profile_count` give the complete fiber of a marked assignment. |
| §195.3 | `no_symmetric_selector` uses a nonzero element whose double is zero. It excludes a single choice respecting both exchange and translation. |

[Comparison.lean](R2D195/Comparison.lean) and [Tables.lean](R2D195/Tables.lean) allow an arbitrary additive abelian group of marks. A selected role witnesses that there is at least one role. Counting uses finite types. For $s$ labeled roles and $K$ marks the unconstrained row has $s-1$ free entries. Every coherent table has $K$ extensions because all common shifts are permitted. Restrictions on joint assignments would require a fresh count.

## From marks to circles

**Theorem 195.2.** [Hopf.lean](R2D195/Hopf.lean) uses `UnitPair` and `UnitTarget` for the sphere equations. For the map `hopf`, the theorems `hopf_continuous`, `hopf_norm`, `hopf_unit` and `hopf_surjective` prove continuity, the norm formula, preservation of the unit condition and surjectivity onto the target sphere. Theorems `hopf_invariant` and `hopf_fiber` identify each fiber with the orbit under a common phase. The proof includes both poles.

The manuscript constructs the join and suspension, gives the homeomorphisms with the spheres, and identifies the local coordinates and their transition. The choice to fill edges and allow continuous shares enters there. The coordinate proof in Lean begins with the displayed sphere equations.

**Theorem 195.3.** The algebraic step `transport_additive` relates changes through an intermediate reference to addition. [Characters.lean](R2D195/Characters.lean) starts with a single continuous additive circle map. Theorem `circle_character` gives its integer multiplier. Then `clockMark_eq`, `clockMark_smul` and `every_clock` connect restriction to finite clocks with divisibility. Theorem `faithful_character` proves the equivalence with preserving or reversing every turn. The test requires every clock size of at least two.

## The two charts in Theorem 195.4

[Charts.lean](R2D195/Charts.lean) presents each disk and its record circle in unwrapped real coordinates $(t,d,x)$. Here $t$ is the local disk radius. In §195.4 of the manuscript the same letter instead denotes the share of the second role. Both disk centers have local radius zero, and their common boundary has local radius one.

A `Chart` gives an unordered multiset of $r$ elements of $\mathbb R/\mathbb Z$ at every triple. The angle $d$ and record $x$ each have period one. At the center all angles give the same value. Real coordinates let the proof work on a simply connected space. Values outside the disk play no role. A family on the disk extends to all real radii by clamping the radius to $[0,1]$.

The function `unordered` forgets the labels of an ordered tuple. A set of collections is open in the quotient topology when its preimage under this function is open. The continuity field of `Chart` tests exactly those sets. This permits the interchange of branches after one turn and retains multiplicity at coincidences.

The predicate `Carries` asks for two such families A and B with the equatorial identity

$$
B(1,d,x+kd)=\{a+\ell d:a\in A(1,d,x)\},
$$

where the braces retain repetitions. The hypothesis specifies the change of local coordinates. The integer winding of the total is a conclusion of the proof.

### Why winding forces divisibility

1. By `total_continuous`, summing all marks gives a continuous circle value. By `sum_translate`, shifting each of the $r$ entries contributes $r$ times the shift to the sum.
2. In [Lifting.lean](R2D195/Lifting.lean), `turns_cover` proves that real turns cover the circle. Applying `lift_total` yields a real lift of the sum on each coordinate space. The proof never chooses one output branch.
3. By `chart_periods`, differences of lifted values over a period are integers. In [Turns.lean](R2D195/Turns.lean), `integral_constant` makes each continuous integer discrepancy constant on a connected domain. The center forces zero angular increment. Theorems `angular_increment` and `integral_shift` control the increments in the base and record directions.
4. Theorems `degree_obstruction` and `degree_from_collection` compare the two totals on the equator. One full turn changes the lifted total by $km$ on the input side and $r\ell$ on the output side for some integer $m$. Thus $km=r\ell$.

### Why every admissible count works

Choose the $r$ marks $[(mx+j)/r]$ for $0\le j<r$. A unit change of the input permutes the marks and a change by $kd$ translates each by $\ell d$. Theorems `rootMark_turn`, `rootMark_translate` and `regular_collection` check the construction. Theorem `root_collection` handles roots for exact comparison. In [Distinct.lean](R2D195/Distinct.lean), `regular_injective` and `distinct_iff` prove that the same sizes work with distinct entries everywhere. They give an existence result for a new choice of rule.

## Least sizes and recursive replacement

| Manuscript | Formal result |
| --- | --- |
| Corollary 195.1 | `unsigned_iff`, `cancel_windings`, `size_iff` and `minimum_size` prove that for nonzero $k$ the allowed positive sizes are exactly the multiples of $D(k,\ell)$. Theorems `exact_iff` and `least_extension` give the exact-reference case. |
| Zero and equal transitions | `unmarked_iff` handles $k=0$ separately. `same_target` permits every positive size when the transitions agree. |
| Corollary 195.2 | `coprime_target` gives $k\mid\ell$ for coprime sizes. For exact extensions, `two_sizes`, `coprime_sizes`, `consecutive_sizes` and `two_turn_doublings` give the gcd test, unit criterion and doubling example. |
| Theorem 195.5 | `compose_sizes` proves existence at the product size. `direct_divides` proves the divisibility of the minima. `round_trip` checks the strict example with transitions $2,1,2$. |

[Recursion.lean](R2D195/Recursion.lean) defines `leastSize`. Its minimum theorem requires nonzero input winding. Composition concerns attainable sizes. Two particular successive choices may return the same final record by different routes.

## Scope of the geometric conclusions

In §§195.5 and 195.11, a choice depending only on the base would also give a rule from the trivial record by ignoring its label. Theorem `no_fixed_finite_choice` excludes every positive finite size for that input and the exact target, including a single choice. The manuscript supplies the passage from the base to this chart statement.

The identification with abstract circle bundles, the reduction of general transitions to integer winding, the variable-weight example and the continuous extension to more than two roles are manuscript arguments. The Lean files establish the coordinate and counting results under the stated comparison and continuity conditions. They make no claim that recursive replacement alone selects this topology or that a physical system must realize it.

[Tests.lean](Tests.lean) contains concrete applications. The [finite checks](checks.txt) separately test representative small instances of the formulas. The [audit](audit.txt) records the dependencies of the compiled theorem declarations.
