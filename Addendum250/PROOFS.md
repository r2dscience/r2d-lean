# A guide to the proofs in Addendum 250

**Josh E. Baker · December 30, 2026 · Author-approved canon publication**

The paper makes two choices explicit. An enclosure specifies which positions count together. It also specifies which replacements are permitted. In §250.2 we allow every bijection that respects the partition into pairs. With only simultaneous reversal the minimum dimension could be one for any number of pairs.

The Lean files use the namespace `R2D`. The [index](THEOREMS.md) gives the fully qualified names and source locations. The count of 153 public declarations includes the lemmas supporting the eight numbered results. The sources use Lean's standard library, with the needed algebraic laws written out.

## Correspondence between the paper and the code

| Paper | Principal Lean declarations | What the proof establishes |
|---|---|---|
| 250.1 | [Square](R2D/Square.lean) · `permitted_iff`, `eight_codes`, `square_relations`, `generated` | Every permitted map has one of eight codes. The codes act faithfully on the four labels and satisfy the dihedral relations. |
| 250.2 | [Square](R2D/Square.lean) · `scalar_obstruction`, `no_faithful_scalar`, `generators`, `transports`, `matrix_comp`, `matrix_injective`, `no_common_eigenvector` | Commuting scalar images lose the half-turn. The two integer matrices act on oriented differences and distinguish all eight codes. The two eigenvector equations have no common nonzero solution under the stated scalar laws. |
| 250.3, upper bound and trace | [Pairs](R2D/Pairs.lean) · `permitted_iff`, `entry_unit`, `matrix_comp`, `matrix_injective`, `trace_difference` | For an arbitrary index type of pairs, each permitted map induces a signed permutation. The corresponding integer matrices are faithful. For a finite complete list of distinct indices, composition is matrix multiplication and the diagonal sum equals fixed positions minus fixed pairs. |
| 250.3, lower bound | [Dimension](R2D/Dimension.lean) · `Flips.dimension_lower_bound` and [Minimum](R2D/Minimum.lean) · `full_group_lower_bound` | Every faithful linear action of the full group with dimension bounded by $d$ has $m\le d$. The proof already works for $2^m$ distinct commuting involutive operators. |
| §250.5 | [Quartic](R2D/Quartic.lean) · `Frame.squares`, `Frame.quartics`, `Frame.same_square_iff`, `Frame.actions` | The chosen roots give complete, distinct lists on both levels. Squaring defines exactly the two pairs. A power fixing the base acts by one affine rule and its induced map on the pairs. |
| 250.4 | [Bridge](R2D/Bridge.lean) · `selection_character`, `root_code_reading`, `det_sub`, `root_polynomial` | In the same root frame, a single replacement acts on both lists. Its trace is the difference of their fixed counts and its determinant is the selection sign. The determinant of $xI-A$ is evaluated directly for every integer $x$. |
| 250.5, finite series | [Expansion](R2D/Expansion.lean) · `forced`, `eta_prefix`, `two_prime_coefficients` | The first ten coefficients after stripping $q$ and putting $t=q^8$ are forced by finite polynomial multiplication. The terms for 17 and 73 agree with direct residue enumeration. |
| 250.5, all odd primes | [Theta](R2D/Theta.lean) · `normalized`, `even_index`, `off_support`, `count_equals_sum` | Given the classical arithmetic inputs below and a complete list of contributing positive indices, the signed sum equals the difference of root counts. |
| 250.6 | [Square](R2D/Square.lean) · `distinct_reflections`, `relabel_invariants`, `matching_up_to_relabel` and [Expansion](R2D/Expansion.lean) · `two_reflection_primes` | Trace, determinant and fixed-pair count classify the actions up to pair-preserving conjugation. The roots at 3 and 7 are checked directly. |
| 250.7, finite part | [Bridge](R2D/Bridge.lean) · `half_turn_recurrence`, `twist_five` and [Global](R2D/Global.lean) · `finite_crt`, `finite_nonsquares`, `finite_twist` | One positive integer is a nonsquare at every prime on an arbitrary finite list of odd primes. The resulting sign changes every odd power coefficient and preserves every even one. The example $d=5$ succeeds at 17 and 73 and fails at 41. |
| 250.7, global part | [Global](R2D/Global.lean) · `split_disagrees`, `no_global_twist`, `finite_match_global_failure` | Under closure under twists and the common splitting hypothesis below, every finite list admits a candidate, while every individual candidate fails at arbitrarily large primes. |
| 250.8 | [Global](R2D/Global.lean) · `finite_list_excluded`, `fixed_family_criterion` | For a fixed finite list of candidates, finite agreement implies one common candidate. The latter proof works for arbitrary tests and response types. |

## How Lean proves the dimension bound

The paper splits commuting involutions into common eigenspaces. The Lean proof builds only the independent vectors it needs. A vector common to the operators records one sign per operator. If fewer than $m$ such vectors have been chosen, the $2^m$ operators cannot be distinguished by their signs on those vectors. Two operators agree on every vector chosen so far.

Faithfulness makes these two operators differ somewhere. The lemma `Flips.separate` constructs a common eigenvector distinguishing them. Its sign pattern is new. The lemmas `Flips.outside` and `Flips.independent_signs` show that vectors with distinct patterns are independent. Repeating the construction gives $m$ independent vectors.

The structure `Space` lists the required laws of zero, subtraction, negation and scalar multiplication. In particular $x=-x$ implies $x=0$. The definition `DimensionAtMost S d` bounds the length of any list whose members each lie outside the span of their successors. These properties hold for the complex spaces in the paper. The use of integer signed matrices over the complex numbers, the usual interpretation of dimension and the equivalence between an invariant line and a common eigenvector in this setting are standard linear algebra steps in the text.

## Arithmetic inputs and limits

**Root field.** The structure `Quartic.Frame` assumes a cancellative commutative multiplicative system, a fourth root of the distinguished element, a primitive fourth root of unity, and the rule that equal squares imply equal or opposite elements. The power in `Bridge.root_code_reading` is odd and fixes the base. The paper constructs the characteristic-zero example and uses the standard finite-field interpretation of Frobenius. Eisenstein's criterion, the field extensions, their Galois theory and the fixed-field theorem are external. The direct modular root lists in `Quartic.lean` use natural-number remainders.

**Selection count.** The input to `Bridge.selection_character` is the closed expression $(n\bmod 2)(-1)^{n(n-1)/2}$. Its interpretation uses the one- and two-selection counts in Addendum 247. The identity of functions at a common integer argument makes no identification of a physical motor with a prime.

**Modular form.** The [form 256.1.c.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/256/1/c/a/), its modularity, character, Hecke recurrence and Artin interpretation are classical input. The paper uses [Jacobi's products](https://dlmf.nist.gov/20.5) and [series](https://dlmf.nist.gov/20.2) to pass from the eta quotient to the signed sum. Lean checks the finite product through $t^9$ separately. It does not formalize infinite products.

**Signed sum.** The hypotheses `Theta.Inputs p` give oddness, existence and uniqueness of the even leg in a sum of two squares for the relevant primes, the square criterion for 2, root-count consequences of cyclicity, and the [quartic residue criterion](https://math.uchicago.edu/~may/REU2018/REUPapers/Skenderi.pdf#page=23). The assumption `Theta.Describes p vs` means that the list has exactly one entry for each positive $v$ occurring in $p=u^2+16v^2$ with $u$ positive and odd. Both signs of $v$ are counted. A prime cannot be a square, so the term $v=0$ is absent at prime indices. The result identifies the sum with the root count difference under these inputs.

**Global comparison.** The theorem `Global.finite_twist` works directly with quadratic residue signs. Interpreting a sign as the action on $\sqrt d$ uses elementary field theory. The theorem `Global.finite_match_global_failure` takes two explicit assumptions. The candidate family contains the quadratic twists of the original trace function (`IncludesTwists`). For each candidate there are arbitrarily large odd primes at which both traces are 2 (`CommonSplit`). The second fact follows in the paper by applying [Chebotarev](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf#page=6) to the common finite extension. The consequence for weight-one newforms uses [Deligne–Serre](https://arxiv.org/pdf/1301.0712#page=1). These applications remain external.

The paper explains an established two-dimensional arithmetic example. The Lean project proves the stated structural results and conditional implications. General Langlands reciprocity and the physical interpretation of an enclosure remain outside the formalization.

## Verification records

Use [the reproduction instructions](README.md) to rebuild. The [axiom report](records/axioms.txt) checks all public declarations. The three standard foundations appearing in the report are `propext`, `Classical.choice` and `Quot.sound`. Twenty-five declarations use no axioms. There are no admitted proofs. The [numerical calculations](records/numerics.txt) are independent of Lean and use no downloaded coefficients.
