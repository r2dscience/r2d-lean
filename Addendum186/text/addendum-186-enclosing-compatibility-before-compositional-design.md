---
r2d_id: "addendum-186"
title: "R²D Addendum 186 — Enclosing Compatibility Before Compositional Design"
subtitle: "Recursive Replacement Without Enumerating Subordinate Realizations"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 186
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-22"
revision_date: "2026-12-22"
canon_revision: "2026-09-25"
approval_date: "2026-12-22"
promotion_basis: "explicit_author_authorization_2026-12-22"
---

**Josh E. Baker** · December 22, 2026  
**Status** Author-approved for canon publication

**We do not have to construct the ways of making a connection before we can establish what those ways have in common. We have to establish what counts as the connection.**

In Addenda 184 and 185 I counted the ways of closing a latch. I could replace the plates without changing the closure of the latch. At the next boundary I could count completed closures without identifying a pair of plates. The next comparison determined what the preceding closure had to preserve.

The same principle applies to the construction of a mechanism. A particular mechanism can admit many compatible subordinate realizations. Before choosing one of them I can establish whether their enclosing relation permits the next connection. If I can carry that relation forward, I need not construct its realizations to compose it with another relation.

This is a consequence of the counting geometry of R²D, not a new law of a particular material. It also has a practical application. [FormalGen](https://github.com/lamm-mit/FormalGen), described by Lee Marom and Markus J. Buehler in their [2026 preprint](https://arxiv.org/abs/2611.41809), reconstructs physical mechanisms as compositions of mathematical maps, checks them in Lean, and tests proposed designs. Its archived models provide a test of the consequences of establishing enclosing compatibility before generating a realization.

## 186.1 The relation that permits a connection

Consider an enclosing count boundary that distinguishes an incoming result $a$ and an outgoing result $b$. Let $h$ identify a subordinate realization. The complete compatible relation is

$$
R(a,h,b).
\qquad\text{(186.1)}
$$

The relation specifies which triples the enclosure permits. The subordinate realizations do not determine the enclosure by adding themselves together.

For the next comparison I may need only to establish whether a compatible realization exists for each proposed pair of boundary readings. I retain

$$
P_R(a,b)\ \Longleftrightarrow\ \exists h\,R(a,h,b).
\qquad\text{(186.2)}
$$

I call $P_R$ the **enclosing continuation profile** for this comparison. It records a joint relation, not a separate list of permissible incoming and outgoing values. Nor is it necessarily the native multiplicity of the boundary. It records whether there is a compatible realization of a particular joint reading.

Let a second relation $S(b,j,c)$ carry the shared boundary reading $b$ to a further reading $c$. Both mechanisms must agree on the entire shared comparison. I write the composed profile as

$$
(P_R\star P_S)(a,c)
\ \Longleftrightarrow\ 
\exists b\,[P_R(a,b)\land P_S(b,c)].
\qquad\text{(186.3)}
$$

**Theorem 186.1.** If the complete joint relation is specified by $R(a,h,b)$ and $S(b,j,c)$ together with their common boundary reading, then

$$
(P_R\star P_S)(a,c)
\ \Longleftrightarrow\ 
\exists b,h,j\,[R(a,h,b)\land S(b,j,c)].
\qquad\text{(186.4)}
$$

This equivalence is exact. In one direction the two profiles supply subordinate witnesses for the same $b$. In the other direction the joint realization supplies both profiles. Relational composition is also associative. The test can therefore be applied at successive boundaries.

The hypothesis about the complete relation is essential. The theorem does not say that arbitrary projections of one enclosing relation can be recomposed. Addendum 122 establishes the obstruction to that operation. Here the common comparison must already contain the distinctions that make the two extensions jointly compatible.

The theorem is independent of the number of subordinate realizations. It admits infinite or continuous domains as mathematical representations. It does not guarantee that a compact, effectively computable profile exists for every relation.

## 186.2 The distinction that has to survive replacement

In Addendum 185 a count could lose the identity of the plates while retaining the position at which the feed must stop. A complete record of the plates was unnecessary. A record that could not distinguish the tenth position from the twelfth was insufficient.

The corresponding statement for a continuation profile is

$$
a\sim_P a'
\ \Longleftrightarrow\ 
\forall b\,[P(a,b)\Longleftrightarrow P(a',b)].
\qquad\text{(186.5)}
$$

**Theorem 186.2.** Two readings can be substituted in every subsequent relational comparison on the specified boundary if and only if their continuation profiles agree.

The forward implication follows by applying the equivalence in (186.5) before the next composition. The converse follows by making a comparison that accepts only a particular $b$. If the two profiles differ at that $b$, the comparison separates them.

A read $q$ of the original boundary is sufficient exactly when

$$
q(a)=q(a')\ \Longrightarrow\ a\sim_P a'.
\qquad\text{(186.6)}
$$

Equivalently, there exists a relation $T$ defined on the retained readings such that $P(a,b)$ and $T(q(a),b)$ agree. Every read sufficient for all such subsequent tests must preserve the distinctions between different profiles. If the permitted future tests are restricted, a still coarser read may suffice. In either case, the enclosing comparison supplies the criterion of sufficiency.

The statement is the compositional counterpart of the recovery criterion of Addendum 185. **The resolution that a mechanism must carry is defined by the enclosing comparison; it is not defined by the resolution at which the mechanism can be described.**

## 186.3 Two exact projections that cannot be recomposed

A shared parameter belongs to the enclosing comparison even when it is not part of the apparent connection between mechanisms. Suppose that the first part admits a realization only at $p=1$, and the second admits one only at $p=0$. Each part is individually compatible. The joint relation has no realization at a common $p$. The failure comes from eliminating the shared comparison before composing the relations.

When two mechanisms depend on an enclosing parameter $e$, retain $P_{R,e}(a,b)$ and $P_{S,e}(b,c)$ with the same $e$. Only after imposing that common comparison may the joint profile existentially eliminate $e$. Thus the enclosing context can change both what a mechanism is and which of its substitutions are permitted.

A second example comes from an archived FormalGen bamboo radial-gradient model. Among its geometric relations is $h=a+b$. For a diagnostic integer comparison, let $a,b\in\{1,\ldots,n\}$. Let the complete relation be

$$
\Gamma_n=\{(a,h,b):1\leq a,b\leq n,\ h=a+b\}.
\qquad\text{(186.7)}
$$

The native count for this *specified mathematical grid* is $n^2$. The fiber at a fixed value of $h$ contains

$$
k_h=\max(0,\min(n,h-1)-\max(1,h-n)+1)
\qquad\text{(186.8)}
$$

pairs. The formula counts the permitted interval of $a$; it need not enumerate the pairs.

If I retain only the exact pairwise projections and join them at $h$, every permissible $a$ is paired with every permissible $b$ at that $h$. The projection onto $(a,b)$ places no further restriction. The resulting count is

$$
\sum_{h=2}^{2n}k_h^2
= n^2+2\sum_{k=1}^{n-1}k^2
=\frac{2n^3+n}{3}.
\qquad\text{(186.9)}
$$

| Reading of the relation, $n=20$ | Admitted triples |
|:--------------------------------|-----------------:|
| Separate scalar projections | 15,600 |
| Joined exact pairwise projections | 5,340 |
| Complete enclosing relation | 400 |

The joined projections admit 4,940 triples that the complete relation excludes. This is not a report of erroneous acceptances by FormalGen. It is a specified comparison of representations using one of its archived equations.

At $h=21$, the first relation $b=21-a$ admits twenty pairs. The deliberately different relation $b=a$ also admits twenty pairs. Every $a$ occurs once and every $b$ occurs once in both relations. The relations have no pair in common on this integer grid. The two counts agree and the two relations do not.

The exact count, the exact separate projections, and the identity of the encompassing domain are different pieces of a comparison, as in Addenda 122 and 177. **It is the enclosing relation that determines which realizations belong to the count. It cannot in general be recovered from their marginal counts.**

## 186.4 The multiplicity of compatible continuations

The Boolean profile in (186.2) establishes whether a joint reading is permitted. It does not count the native ways of realizing it. An enclosing boundary that distinguishes differences in multiplicity must retain the conditional count as well. Let

$$
W_R(a,b)=|\mathfrak M_R(a,b)|
\qquad\text{(186.10)}
$$

where $\mathfrak M_R(a,b)$ is the native class of compatible realizations for the specified joint reading. Then $P_R(a,b)$ is equivalent to $W_R(a,b)>0$ when that class is finite and $P_R$ describes its support.

I can substitute two readings in every finite count-weighted continuation test precisely when the conditional counts agree at every continuation. This is a stronger requirement than agreement of the support alone: a continuation can accept the same result and be admitted in a different number of ways. A test accepting one selected continuation detects the difference.

Suppose the enclosing count domain for a composite has a specified bijection with the disjoint union, over its shared readings $b$, of the products of the two native classes. This means the enclosing comparison actually permits independent choices of the two realizations conditional on $b$, identifies each composite realization exactly once, and distinguishes the different classes $b$ in that count. Then

$$
W_{RS}(a,c)=\sum_b W_R(a,b)W_S(b,c).
\qquad\text{(186.11)}
$$

**Theorem 186.3.** Under that native-domain factorization, (186.11) is the count of the composite. The purely mathematical finite sum-product operation is associative; its interpretation as a native count must be justified at every cut. A common scalar count or an agreement of separate supports does not establish the required factorization.

Here the arithmetic follows the specified enclosing geometry of the count. Multiplication and addition describe the products and disjoint classes that the enclosure admits. They do not establish that independent native choices exist. This is the same distinction between counted ways and a Boolean reading of shared compatibility made in Addenda 172 and 182.

## 186.5 A physical model read at its boundary

The PNIPAM bilayer in the FormalGen archive admits two longitudinal free strains that depend on a common temperature change $t$.

$$
\epsilon_l=-\frac{57}{10000}t,
\qquad
\epsilon_h=-\frac{18}{10000}t,
\qquad 0\leq t\leq19.
\qquad\text{(186.12)}
$$

The archived fixed material and thermal parameters are part of this example's enclosure. They are not primitive R²D properties. In the reconstructed encoded node there are sixteen scalar variables and fifty-eight constraints. Fourteen variables can be eliminated. The remaining joint profile, after simplifying redundant inequalities, is

$$
-0.1083\leq\epsilon_l\leq0,
\qquad
18\epsilon_l=57\epsilon_h.
\qquad\text{(186.13)}
$$

The profile is exact for the encoded model. Independent solver checks tested both implications. Lean proves the corresponding elimination of the common temperature from (186.12). In particular, the eliminated temperature can be recovered as $-10000\epsilon_l/57$.

Now attach a hypothetical receiver that requires $\epsilon_h\leq k$. This receiver is a deliberately simple continuation test, not a claim about a specific archived component. The resulting comparison admits precisely

$$
-0.1083\leq\epsilon_l\leq0,
\qquad
18\epsilon_l\leq57k.
\qquad\text{(186.14)}
$$

This result does not require constructing a material state for every temperature. The profile carries the common-temperature relation through the next comparison. When a particular realization is required, one may reconstruct a witness separately.

The relationship is the same throughout the permitted continuum. A discrete diagnostic grid of twenty temperatures yields twenty joint strain pairs, not the four hundred pairs admitted by combining the independent strain projections. The counting grid and the continuous physical model are separate descriptions.

## 186.6 A computational application to FormalGen

The preceding results suggest two operations that can supplement FormalGen's existing verification and proof-reuse architecture. The first excludes a sequence when a necessary enclosing compatibility condition fails. The second retains an exact symbolic continuation profile associated with the complete represented boundary, so that later compositions can reuse it.

I compared these operations locally on a frozen snapshot of the FormalGen benchmark containing 5,953 candidate chains. The reconstructed direct-transfer constraint encoding retains supported archived constraints and relaxes unsupported syntax or ambiguous routes. This is not a replay of FormalGen's entire agentic system. In particular, a stored absence of a witness does not prove that a candidate is impossible.

For the first operation, contextual sign restrictions excluded 375 of the 2,383 candidates without stored witnesses. None of the 3,570 candidates with a stored witness was excluded. The Lean certificate replay verified all 375 finite encoded exclusions, comprising 12,404 restriction steps. An independent time-limited real constraint solver classified 304 of these cases as unsatisfiable and left 71 unresolved. It found no satisfiable case among the excluded encodings. The external translation into the finite sign relations is not itself fully verified in Lean. A matched 400-candidate solver pilot, including common formula construction and the separately measured screening cost, reduced elapsed time from 43.51 to 36.08 seconds (17.1%). It avoided 29 solver calls. Formal certificate generation and replay were not included in those timings.

For the second operation, symbolic elimination retained the variables and constraints of each connected boundary. It eliminated internal variables using exact algebraic substitutions and interval restrictions where possible, leaving residual existential constraints where it could not safely eliminate them.

| Across the 5,953 reconstructed chains | Original encoding | Boundary profile encoding |
|:------------------------------------|------------------:|--------------------------:|
| Scalar variables | 713,518 | 205,278 |
| Scalar constraints | 2,918,777 | 787,487 |
| Median variable count per chain | 110 | 31 |

The aggregate variable and constraint counts fell by 71.2% and 73.0%, respectively. These are counts of the symbolic representations, not physical native multiplicities. Some formulas grew in textual size despite having fewer variables and constraints. Only twenty-one chains lost every occurring non-boundary variable with no recorded translation omission. Both systems returned satisfiable results for all twenty-one. All sixty-three constituent local block instances passed the two directional solver checks; repeated instances are included.

For an independent check of the compiler on forty-five distinct local profiles, every forward counterexample query returned unsatisfiable. Forty-one reverse counterexample queries with reconstructed witnesses returned unsatisfiable and four were unresolved within the solver budget. No counterexample was found. This is an independent test of the symbolic compiler, not a Lean proof of all its transformations or of the fidelity of the source translation.

The cost of constructing a profile is itself relevant. A cold pilot on eighty-five chains spent approximately 35.7 seconds compiling profiles, while the subsequent solving time decreased from 12.05 to 6.20 seconds. It did not save elapsed time for those one-time queries.

A separate replay selected one hundred archived chains already covered by forty-five stored profiles. With the same reconstructed solver, alternating solve order and including common formula construction and profile lookup/composition costs, the measured times were 14.22 seconds without cached profiles and 5.59 seconds with them. This is a 60.7% reduction. Nine cases unresolved by the baseline within its solver budget were resolved as satisfiable by the projected encoding. There was no direct satisfiable/unsatisfiable disagreement.

| Processing alternative | Elapsed time, seconds |
|:-----------------------|---------------------:|
| Reconstructed solver without cached profiles | 14.22 |
| Reconstructed solver with cached profiles | 5.59 |

The replay is conditional on cache coverage and does not include the cost of creating the registry or finding covered candidates. It is not a general speedup claim or a measured change to the original FormalGen pipeline. Its result establishes the practical value of reusing preserved compatibility under the stated test. A native FormalGen integration and a faithful verified translator remain further engineering and validation work.

## 186.7 Composition before construction

FormalGen is already a sophisticated example of the mathematical description and verification of physical mechanisms. It enforces joint constraints and retains verified constructions. The results here do not identify an error in that architecture. They identify a possible extension: retain the enclosing relation that permits a construction, including its common context and, when required, its conditional multiplicity, before selecting a particular subordinate realization.

The operations used here have mathematical antecedents in relational composition, projection, exact variable elimination and cached constraint solving. Their use is not a claim that R²D invented them. R²D supplies the causal and count ordering: the geometry of permitted joint distinctions precedes arithmetic evaluation, physical parameterization and the computation of a realization.

This extends the result of Addendum 180. A computation is a reading of a compatibility relation. A computational design system need not reconstruct the whole subordinate realization domain for every such reading. When the enclosing comparison admits a sufficient representation, the system can compose these representations and construct an admissible realization when it needs one.

**The composition of compatible mechanisms need not proceed through the composition of their subordinate realizations. It can proceed through the recursive composition of the enclosing relations that permit those realizations.**

---

### Verification and sources

The accompanying Lean development for Addendum 186 establishes the general relational equivalences, the sufficiency criterion, the conditional native-count formula under explicit domain equivalence, the finite bamboo comparison and the reduced bilayer comparison, and replays the 375 finite sign-exclusion certificates. The Lean proofs establish the mathematical implications of their hypotheses. They do not certify the entire Python compiler, empirical material behavior, or a universal computational improvement.

- R²D Part I (authoritative September 25, 2026 revision); [Addendum 105](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-105-the-observational-inversion.md), [120](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-120-boundary-owned-identity-and-the-algebra-of-recursive-replacement.md), [122](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-122-enclosing-compatibility-before-categorical-composition.md), [152](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-152-states-and-processes-as-complementary-reads-of-enclosing-compatibility.md), [172](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-172-what-does-multiplication-preserve.md), [177](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-177-what-did-boltzmann-count.md), [180](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-180-computation-and-recursive-replacement.md), [182](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-182-counting-before-the-shared-index.md), [184](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-184-area-before-radius-in-mathematics-and-physics.md), and [185](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.md).
- Lee Marom and Markus J. Buehler, *FormalGen: Agentic formalization and verification of physical mechanisms for compositional design* (2026), [arXiv:2611.41809](https://arxiv.org/abs/2611.41809); [software and benchmark repository](https://github.com/lamm-mit/FormalGen).
- R²D–FormalGen research checkpoints, stages 1–3, December 22, 2026. The frozen benchmark snapshot was taken from the repository revision `270a09927bb91dbad93856980f4d0db177644c81`. The archives contain the snapshot, original-source license, sign and projection compilers, certificate traces, solver tests, timings and reproduction instructions.
