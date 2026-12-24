---
r2d_id: "addendum-196"
title: "R²D Addendum 196 — Enclosing Compatibility Before Computational Construction"
subtitle: "Designing the capacity for replacement"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 196
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-23"
revision_date: "2026-12-23"
canon_revision: "2026-09-25"
approval_date: "2026-12-23"
promotion_basis: "explicit_author_authorization_2026-12-23"
---

**Josh E. Baker** · December 23, 2026  
**Status:** Author-approved for canon publication.

**Two mechanisms can lack the capacity to replace their subordinate realizations independently and yet have that capacity when a larger enclosure defines their joint realization. Can I design the enclosure before I design the mechanisms of replacement?**

In Addendum 194 I established a counting criterion for deniable computation. The existence of an alternate account is insufficient: the enclosing comparison must admit replacements across the whole specified realization domain. In Addendum 186 I established that enclosing continuation profiles can be carried through a composition without constructing all the subordinate realizations. Here I combine these results. I ask whether the criterion of Addendum 194 can become a method of computational construction.

The question is not whether an occurrence can be changed after it occurs. It cannot be changed by changing its account. The question is whether the encompassing comparison admits different accounts of the retained occurrence, whether the whole count permits their substitution, and whether the substitution can be constructed from the distinctions available to the claimant.

## 196.1 The count that precedes the construction

Let $X$ and $Y$ be original and alternative reference domains of equally weighted realizations, each of cardinality $N>0$. Let $E\subseteq X\times Y$ specify the admissible replacements, including the public record to be preserved, the disclosed private distinctions, the joint consistency requirements and the reference experiment. The actual retained record is a read of this enclosing comparison, not the organizing boundary itself.

Suppose the comparison permits the exact representation

$$
X=\bigsqcup_i X_i,\qquad
Y=\bigsqcup_j Y_j,\qquad
w_i=|X_i|,\quad v_j=|Y_j|.
\qquad\text{(196.1)}
$$

For each pair of classes suppose that either every member of $X_i$ can be replaced by every member of $Y_j$, or none can. Write $A_{ij}=1$ for the first case. This is a condition on the complete joint relation, not a statement that equal marginal counts establish compatibility.

Choose nonnegative integer counts $c_{ij}$ satisfying

$$
\sum_j c_{ij}\leq w_i,\qquad
\sum_i c_{ij}\leq v_j,\qquad
A_{ij}=0\ \Longrightarrow\ c_{ij}=0.
\qquad\text{(196.2)}
$$

The maximum admitted total is

$$
M=\max_c\sum_{i,j}c_{ij}=N-D(E),
\qquad\text{(196.3)}
$$

where $D(E)$ is the enclosing replacement deficit of Addendum 194. The capacities in (196.2) may be solved as an integral bipartite maximum-flow problem: the two sets of class vertices have incoming and outgoing capacities $w_i$ and $v_j$, respectively, and admitted class edges have capacity $N$. The equality in (196.3) follows from Theorem 194.2 and the partition into complete admitted rectangles. Every matching induces such counts. Conversely, a feasible allocation partitions each class into disjoint slots which can be paired across the indicated rectangles. Thus the compressed allocation does not lose or invent replacements.

An admitted-rectangle underapproximation can still supply a constructive allocation, but its optimum need not be the exact optimum of the original relation. A purported representation that adds inadmissible pairs cannot certify a replacement.

**Theorem 196.1 (constructive capacity allocation).** Suppose the exact classes in (196.1) admit effective bijections between their members and the integer intervals $[0,w_i)$ and $[0,v_j)$. An integral allocation (196.2) constructs a partial injective admitted replacement of cardinality $\sum_{ij}c_{ij}$ without enumerating the subordinate realizations.

**Proof.** Partition the rank interval of each original class into slots of lengths $c_{ij}$, ordered by $j$. Partition the target interval of each target class into slots of the same lengths, ordered by $i$. Let $s_{ij}$ and $t_{ij}$ be their respective starting ranks. If an original realization of class $i$ has rank $r$ in its slot for class $j$, assign the target rank

$$
r'=t_{ij}+r-s_{ij},\qquad
s_{ij}\leq r<s_{ij}+c_{ij}.
\qquad\text{(196.4)}
$$

This belongs to the corresponding target interval. Distinct original slots have disjoint target slots, and translation is injective within each slot. The inverse is the reverse translation. Positive allocation requires $A_{ij}=1$, so unranking gives an admitted replacement. The unused original slots account for the unpaired occurrences. $\square$

With a maximum allocation, the matched count is $N-D(E)$. Sending every unmatched realization to a designated failure outcome gives an output law at total variation distance $D(E)/N$ from the uniform target. This is optimal by Addendum 194. If $D(E)=0$, the replacement is a bijection.

The computation of rank requires an effective coordinate system on the already established class. The feasibility of that computation is not a consequence of the count alone. For explicit polynomially many classes and edges, polynomial bit-length capacities and polynomial-time class lookup, rank and unrank, the whole construction, including the allocation, takes polynomial time in these represented quantities. Standard integral maximum flow is polynomial in the represented graph size, with arithmetic on the capacity integers. It need not be polynomial in the number of bits required to describe an arbitrary succinct relation whose classes are themselves inaccessible.

If rational weights are represented by integer copies as in Addendum 194, the claimant must also be able to realize the copy index with its specified conditional distribution. Replication alone does not supply that algorithm.

## 196.2 The common count of more than two claims

Let $b$ retain the distinctions that must be the same in every permitted comparison and let $m$ identify a claim. Suppose that the count of the native fiber $\mathcal H_{b,m}$ is independent of $m$:

$$
|\mathcal H_{b,m}|=C_b.
\qquad\text{(196.5)}
$$

Assume all cross-claim replacements within each $b$ are admitted, or explicitly verify that the replacements constructed below are admitted. Let

$$
r_{b,m}:\mathcal H_{b,m}\longleftrightarrow [0,C_b)
\qquad\text{(196.6)}
$$

be a supplied rank equivalence and its inverse. The common count is defined by the encompassing comparison. The rank is a coordinate on this count; its numerical value is not an organizing cause or a physical quantity that must be transported.

**Theorem 196.2 (coherent replacement).** The family

$$
F_{m\to m'}(b,h)
=\big(b,r_{b,m'}^{-1}(r_{b,m}(h))\big)
\qquad\text{(196.7)}
$$

preserves the complete retained distinction $b$ and the common rank, and satisfies

$$
F_{m\to m}=\mathrm{id},\qquad
F_{m'\to m''}\circ F_{m\to m'}=F_{m\to m''}.
\qquad\text{(196.8)}
$$

Consequently each replacement is a bijection with inverse $F_{m'\to m}$.

**Proof.** The first coordinate does not change. Composition cancels the inverse rank equivalence of the intermediate claim. Identity and the inverse follow by taking the relevant claims equal. $\square$

Under uniform native counts, every replacement produces the target law exactly. The same holds for a specified common distribution over $b$ and uniform conditional law within each fiber. A new pair of claims does not require a new allocation. This is composition at the specified fixed comparison. It is not a guarantee for repeated or adaptive disclosures when a reader retains additional distinctions from earlier claims.

How can the coordinate system be constructed without enumerating its domain? For a finite deterministic automaton whose states describe exactly the relevant remaining compatibility, let $C(\ell,s)$ count its accepted $\ell$-step continuations from state $s$. If the transition on symbol $a$ is $T(s,a)$, then

$$
C(0,s)=\mathbf{1}_{s\text{ accepting}},\qquad
C(\ell,s)=\sum_a C(\ell-1,T(s,a)).
\qquad\text{(196.9)}
$$

The disjoint alternatives counted by this recurrence are defined before the addition. A lexicographic rank is obtained by counting the branches preceding the realized branch; unranking selects the branch whose count interval contains the rank. With $q$ states, $a$ symbols and $n$ steps, constructing the table requires $O(nqa)$ integer additions, and a rank or unrank requires $O(na)$ count operations. The integers have at most $O(1+n\log a)$ bits. This is the established mathematics of enumerative coding [1]. Here it supplies a coordinate system for the replacement theorem, not an origin for the enclosing relation. The same principle applies to an exactly represented acyclic continuation tree with a compact count table. Arbitrary compatible relations need not admit such a table.

## 196.3 When two imperfect replacement capacities become one

Consider a component with retained distinction $b=0$ or $1$. Define its two conditional count domains by the following comparison.

| Retained distinction | Original count | Alternative count |
|:---------------------|---------------:|------------------:|
| 0 | 2 | 1 |
| 1 | 1 | 2 |
| Total | 3 | 3 |

Every original can be replaced by every alternative with the same retained distinction, and none with a different one. There are three realizations of either claim but only two matched replacements. The one missing replacement is the deficit.

Make two such components. Preserve both labels. Conditional on the pair of labels, permit the full product of native local choices, and permit replacement of the joint realization between the two claim domains.

| Joint retained distinction | Original count | Alternative count | Matched count |
|:---------------------------|---------------:|------------------:|--------------:|
| 00 | 4 | 1 | 1 |
| 01 | 2 | 2 | 2 |
| 10 | 2 | 2 | 2 |
| 11 | 1 | 4 | 1 |
| Total | 9 | 9 | 6 |

Matching the two components independently matches four out of nine. Matching the joint realization matches six out of nine. I have changed neither the local counts nor the retained label pair. I have changed the comparison: now the substitution must preserve the complete pair, not the allocation of subordinate distinctions to the two constituents. In the mixed-label cases, a private choice present in one component can be represented in the other in the alternative account. This requires access to the joint realization or another admitted way to implement the joint substitution.

**Theorem 196.3 (conditional joint capacity).** Let the original and alternative count domains be partitioned by a common retained distinction $b$, with native fiber sizes $u_b$ and $v_b$. Suppose the admitted relation is precisely equality of this retained distinction, so all within-fiber replacements are allowed. The optimal matched count is

$$
M=\sum_b\min(u_b,v_b).
\qquad\text{(196.10)}
$$

For equal total counts $N$, the deficit is

$$
D=N-M=\frac12\sum_b|u_b-v_b|.
\qquad\text{(196.11)}
$$

**Proof.** Match the ranks from zero to $\min(u_b,v_b)-1$ within each common fiber. No matching can exceed either of its fiber cardinalities. Summing over disjoint fibers gives the optimum. The identity $2\min(u,v)=u+v-|u-v|$ gives (196.11). $\square$

For two independent native count factors, the corresponding local bound satisfies

$$
\min(a,b)\min(c,d)\leq\min(ac,bd).
\qquad\text{(196.12)}
$$

Both products on the right bound the product on the left. The inequality can be strict, as in the table. This does not contradict Theorem 194.4, which established a sufficient condition for composing **exact** replacements. It shows why independently optimal partial replacements need not compose to an optimal joint partial replacement.

For $n$ copies of the component with a fixed complete label sequence containing $k$ zeros, the original count is $2^k$ and the alternative count is $2^{n-k}$. These are products conditional on the common label sequence. The full counts are both $3^n$. Independently matched replacements have cardinality $2^n$. Theorem 196.3 gives the joint optimum

$$
M_n=\sum_{k=0}^{n}\binom nk 2^{\min(k,n-k)}.
\qquad\text{(196.13)}
$$

There are $\binom nk$ retained label sequences at each $k$, and each contributes its smaller count. Thus the sum counts mutually exclusive classes rather than allowing one class to replace another. The corresponding success fractions in the uniform finite model are:

| Components | Separate replacement | Joint replacement |
|-----------:|---------------------:|------------------:|
| 2 | 44.4444% | 66.6667% |
| 8 | 3.90184% | 34.6594% |
| 32 | 0.000231782% | 5.40482% |
| 128 | $2.88615\times10^{-21}$% | 0.0106489% |

The global replacement is still imperfect on this unrestricted domain. A gain in capacity is not exact deniability.

## 196.4 Designing the capacity for replacement

Let the encompassing comparison now require exactly as many zero labels as one labels. This is a condition for being one joint realization, not a selection made after the realization has been counted in the unrestricted experiment.

For $n=2p$, every admitted sequence has $p$ zero labels and $p$ one labels. Its original and alternative conditional counts are exactly

$$
u_b=v_b=2^p.
\qquad\text{(196.14)}
$$

**Theorem 196.4 (enclosing balance).** On the balanced domain just specified, the full admitted cardinality for either claim is

$$
N_{2p}=\binom{2p}{p}2^p,
\qquad D=0.
\qquad\text{(196.15)}
$$

An exact admitted joint replacement is constructible without enumerating the boundary label sequences or their subordinate realizations.

**Proof.** There are $\binom{2p}{p}$ admissible label sequences. Each has equal conditional counts by (196.14), so Theorem 196.3 establishes zero deficit. For a given label sequence, use a mixed-radix rank with one or two choices at each component, as specified by the original claim. Unrank the same number with the radices specified by the alternative claim. The complete label sequence is retained. Theorem 196.2 gives the inverse and preserves the native uniform count. A direct generator of the balanced domain can select a label sequence by unranking the fixed-weight binary words using (196.9), and select the private rank by $p$ uniform bits. Thus sampling the restricted domain need not entail rejecting unbalanced histories. Each replacement then uses a traversal of $2p$ integer-coordinate steps involving at most $p+1$-bit ranks, rather than a traversal of its realized possibilities. $\square$

At 256 components the balanced relation defines approximately $5.77\times10^{75}$ common retained label classes and approximately $1.96\times10^{114}$ possible realizations of either claim. A rank in any one class has 128 bits. The number of classes is too large for the explicit capacity graph of Section 196.1; the fixed-weight constraint supplies its balance symbolically.

The gain is not obtained by improving the local component. Under the unrestricted domain it had the capacity to replace two out of three. Nor have I repaired the unrestricted domain at no cost: I have designed a different domain whose admissible joint realizations have exact balance. Its correctness and other desired computational behavior must be established within that domain.

**The enclosing count can establish a capacity for joint replacement that no individual component possesses.**

## 196.5 What the claimant can construct

The distinction between existence and efficient accessibility remains. Consider a family of permutations $P$ on finite binary words, assumed to be efficiently evaluable but computationally hard to invert on uniform inputs. The relation $E(x,y)$ defined by $P(y)=x$ is efficiently testable and has a unique bijective replacement. It has zero deficit. Yet an efficient construction of the replacement for arbitrary such relations would invert the assumed one-way permutation. This is a conditional obstruction, not an unconditional complexity lower bound. A small description of admissibility is not necessarily an effective rank or replacement coordinate system.

A second distinction concerns distributed access. Let two participants hold separate private bits $a$ and $b$. Suppose the only admitted joint replacement is $(a,b)\mapsto(b,a)$. This is a bijection. It cannot in general be implemented as independent maps $(f(a),g(b))$. Fix the first bit and vary the second; $f(a)$ would have to assume two different values. For uniform independent inputs at most two of the four pairs can satisfy both equations for any fixed pair of local maps, because each $a$ allows at most one $b$. Independent shared randomness merely averages deterministic strategies and cannot improve this upper bound.

This example is not a deniable communication protocol. It isolates a requirement for one: in a bideniable system the replacement procedures must use the states actually available to each claimant. A joint count or centrally computed rank does not establish their feasibility. The product condition in Addendum 194 provides one sufficient local architecture, but a different distributed construction must establish its own access conditions.

The preceding results establish exact finite laws in specified comparisons. A cryptographic protocol must also establish correctness, the full reference experiment and indistinguishability under the required coercion and computational restrictions. For example, if two actual experiments are computationally indistinguishable from two corresponding ideal experiments with respective advantage bounds $\eta_0$ and $\eta_1$, and the ideal view laws differ by total variation at most $\epsilon$, then the triangle inequality gives the actual distinguishing-advantage bound

$$
\eta_0+\epsilon+\eta_1.
\qquad\text{(196.16)}
$$

The count theorem may supply the ideal $\epsilon$ but does not supply the two simulation bounds. The correctness obstruction of Addendum 194.6 is still operative. Fully deniable interactive encryption in the standard cryptographic literature relies on separately established cryptographic constructions and assumptions [2,3]. I have not built a new encryption protocol or shown that those assumptions can be eliminated.

## 196.6 Tests of the construction

The accompanying local implementation performs integer maximum-flow allocation between classes, translates rank slots, counts accepted finite-state sequences, and implements the mixed-radix replacement without listing the large domains.

| Test | Result |
|:-----|:-------|
| Weighted class allocations compared with expanded matching, Hall deficit and rank-image checks | 5,608 passed |
| Six-class weighted allocation at 257-bit capacity scale | $3(2^{256})+1$ matched; zero deficit |
| Small mixed-radix histories, exhaustive | 9,840 checked, including 1,308 balanced histories |
| Balanced 256-component replacement | 2,000 sampled forward/inverse checks passed |
| Finite-state paired rank/unrank, small domains | 1,022 exhaustive paired checks passed |
| Finite-state paired rank/unrank, length 256 | 1,000 sampled paired checks passed |
| Independent two-bit swap strategies | All 16 deterministic strategy pairs checked |

The class allocations were checked against independent enumerations only at small sizes. The large counts are exact integer computations and the corresponding large realization checks are sampled. These results do not constitute a performance benchmark of an existing cryptographic protocol.

The Lean development contains 24 named theorems and formalizes the common-rank and cell-slot equivalences, interval admissibility and noncollision, optimal fiber matching, joint count inequality, balanced capacity, and local-access obstruction. The maximum-flow solver and sequence rank implementation are tested, not verified as complete algorithms in Lean. The general counting and complexity arguments above state their hypotheses explicitly. No cryptographic security game is discharged by these proofs.

## 196.7 The enclosure precedes the algorithm

The construction is therefore conditional, but its ordering is general: define the complete comparison; retain the joint continuation classes and their count capacities; establish whether their replacement allocation is sufficient; select a coordinate system accessible to the claimant; construct the subordinate account when required. Where I can design the enclosing relation, I can also design the capacity for its replacement. Where I cannot, the same count identifies what a proposed substitution cannot accomplish.

This carries the argument of Addenda 178 and 180 into computational construction. Information is a metaphor we use to account for replacement. A quantity of information assigned to a private realization neither creates its alternatives nor establishes their accessibility. The organizing compatibility is supplied by the encompassing comparison. The numerical rank is a reading of that organization and the executable algorithm is a means of constructing an admitted realization.

**Design does not have to begin with the operations of the ones. It can begin with the compatibility of the One that establishes which operations can replace one another.**

---

### Verification and references

- R²D Part I (September 25, 2026 revision); [Addendum 105](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-105-the-observational-inversion.html), [Addendum 180](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-180-computation-and-recursive-replacement.html), [Addendum 186](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-186-enclosing-compatibility-before-compositional-design.html), and [Addendum 194](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-194-deniable-computation.html). Addenda 178, 185, 191 and 193 supply the distinctions concerning information, finite readability and retention.
- Accompanying Lean project, theorem index, local axiom audit and reproducible diagnostics (Addendum 196 source and proof bundle, December 23, 2026).

[1] T. M. Cover, *Enumerative source encoding*, IEEE Transactions on Information Theory **19** (1973), 73–77. [Article](https://ieeexplore.ieee.org/abstract/document/1054929).

[2] R. Canetti, C. Dwork, M. Naor and R. Ostrovsky, *Deniable Encryption*, CRYPTO 1997. [Paper](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/deniable.pdf).

[3] R. Canetti, S. Park and O. Poburinnaya, *Fully Deniable Interactive Encryption*, CRYPTO 2020. [Preprint](https://eprint.iacr.org/2018/1244).
