---
r2d_id: "addendum-194"
title: "R²D Addendum 194 — Deniable Computation"
subtitle: "Enclosing compatibility, replacement capacity, and the readability of computational histories"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 194
text_status: "authoritative"
review_status: "author_approved"
publication_status: "published"
indexable: true
math_representation: "LaTeX"
source_format: "author_approved_markdown"
date: "2026-12-23"
canon_revision: "2026-09-25"
approval_date: "2026-12-23"
promotion_basis: "explicit_author_authorization_2026-12-23"
---

**Josh E. Baker** · December 23, 2026  
**Status:** Author-approved for canon publication.

**A faithful record of an occurrence need not distinguish the realization of that occurrence. The alternatives that a record leaves readable are established by the enclosing comparison, not by the information we attribute to the record.**

In Addendum 178 I described information as a metaphor we use to account for replacement. In Addendum 186 I established when a relation can be carried through subsequent comparisons without constructing its subordinate realizations. In Addenda 191 and 193 I distinguished what is retained from what can be recovered by reading the retention. Here I ask whether that same counting architecture provides a constructive principle for deniable computation.

The application is to deniable encryption, introduced by Canetti, Dwork, Naor and Ostrovsky [1] and extended to fully deniable interactive encryption by Canetti, Park and Poburinnaya [2]. A public discussion of Claude's reported note “To Lie Add One” describes a scheme in which a private binary counter can be advanced to support an alternative account of a communication [3]. I use that description to motivate a finite count, not as an independently verified cryptographic proof. The analysis does not require its specific implementation.

## 194.1 The retained occurrence and its possible realizations

Let $t$ be a public transcript, $m$ the message in an honest execution, and $h$ a subordinate computational realization. The transcript is not the enclosing boundary. It is a retained read. The encompassing relation determines which transcripts, messages, records, claims and subsequent comparisons are compatible.

Write that relation as $R(t,m,h)$ and the class compatible with a specified transcript and message as

$$
\mathcal H_{t,m}=\{h:R(t,m,h)\}.
\qquad\text{(194.1)}
$$

If $\mathcal H_{t,0}$ and $\mathcal H_{t,1}$ are nonempty, the transcript alone does not identify a message within this specified mathematical model. This does not yet establish deniability. An alternative may exist without being constructible from the distinctions available to a claimant. It may also fail a subsequent comparison. Two classes of the same size need not have the same joint continuation profile (Addendum 186).

We must specify the comparisons that remain available after disclosure. A claimant may provide keys, randomness, or other records. The comparison may include the claims of another participant and tests of their joint consistency. It may be restricted to an observer with finite computational resources. The actual computational occurrence is not changed by a subsequent claim.

Take two finite count domains $X$ and $Y$ of equally weighted distinguishable realizations (or of copies representing the weights of a specified finite distribution), with $|X|=|Y|=N>0$. The target domain is defined by the reference experiment appropriate to the claimed message or combination of claims. For exact honest-opening deniability it represents the honest alternative view. For other definitions it may represent a stipulated reference or simulated view. When some private distinctions are unobservable, the target count must represent the **view** required by the test, not an unnecessarily fine private history.

Let $E(x,y)$ mean that $y$ is an admissible replacement account for $x$: the record required to stay fixed is preserved, and the required constraints on the replacement account are satisfied. This includes any fixed transcript, public setup and shared context. Admissibility here is a specified relation; no algorithmic efficiency follows from its definition.

For a subset $S\subseteq X$ define the joint continuation set

$$
\Gamma_E(S)=\{y\in Y:\exists x\in S\ E(x,y)\}.
\qquad\text{(194.2)}
$$

Unlike separate counts of what each claimant might report, this relation preserves the distinctions that constrain their replacements together.

## 194.2 Enclosing replacement capacity

**Theorem 194.1 (exact replacement).** An admissible bijection $f:X\to Y$, satisfying $E(x,f(x))$ for every $x$, exists exactly when

$$
|\Gamma_E(S)|\geq |S|\quad\text{for every }S\subseteq X.
\qquad\text{(194.3)}
$$

**Proof.** An admissible bijection maps every $S$ injectively into $\Gamma_E(S)$. Conversely, apply the finite marriage theorem of Hall [4] to the family of permitted continuations of each $x$. Condition (194.3) supplies a distinct representative for every original realization. Equal finite domain sizes make the injection a bijection. $\square$

This is not a new proof of Hall's theorem. It is a criterion from the mathematics of compatible replacements, applied to the complete comparison specified above.

The count $N$ does not determine whether the comparison has sufficient replacement capacity. For example:

| Original realization | Permitted alternative realizations |
|:---:|:---|
| A | W |
| B | W |
| C | X, Y |
| D | Y, Z |

Both domains contain four realizations. Each original has an alternative and every target has an antecedent. But $\Gamma_E(\{A,B\})=\{W\}$. Two original realizations compete for one replacement. No bijection exists.

For exact deniability in the ideal finite experiment, an admissible bijection is sufficient to reproduce the uniform target law. The comparison must include the entire required view, not simply a selected counter or public message. Equal law of a complete view guarantees equal law of every subsequent test using only that view and independent randomness. Conversely, equality for every test includes the indicator of each view. A probabilistic or computational description can be made only after the view and its native count have been specified.

## 194.3 The count of the failure of replacement

Define the maximum enclosing replacement deficit by

$$
D(E)=\max_{S\subseteq X}\left(|S|-|\Gamma_E(S)|\right).
\qquad\text{(194.4)}
$$

The empty subset ensures $D(E)\geq0$.

**Theorem 194.2 (optimal replacement deficit).** The maximum number of original realizations that can be paired injectively with admitted target realizations is $N-D(E)$.

**Proof.** A partial injective replacement can match at most $|\Gamma_E(S)|$ members of any $S$. Thus it must leave at least $D(E)$ original realizations unmatched.

For the converse, introduce $D(E)$ new, distinct exception labels, disjoint from $Y$, available to every original realization. For every nonempty $S$, the augmented continuation set has size $|\Gamma_E(S)|+D(E)\geq|S|$. The empty subset satisfies the condition as well. Theorem 194.1's Hall injection argument yields an injection into the enlarged domain (surjectivity is not needed). At most $D(E)$ original realizations use the exception labels. Removing those pairs leaves at least $N-D(E)$ admitted pairs. $\square$

For the four-realization example, $D(E)=1$. One quarter of the native count cannot be matched.

There is a stronger statement for the normalized read. Permit a deterministic replacement that can use an explicit failure outcome for an original with no permitted target, and also permit noninjective replacements. It must otherwise follow $E$. Consider the uniform original and the uniform target distribution. Their minimum attainable total variation discrepancy after replacement is

$$
\epsilon_{\min}=\frac{D(E)}{N}.
\qquad\text{(194.5)}
$$

**Proof.** Any replacement, including a randomized one, sends all original mass from $S$ into $\Gamma_E(S)$ if it is admitted. Count the event $\Gamma_E(S)$ together with the explicit failure outcome if used. Its normalized count under the replacement law is at least $|S|/N$, whereas the uniform target law assigns $|\Gamma_E(S)|/N$ to it. This establishes the lower bound.

For attainment use a maximum matching. Send the remaining originals to any admitted target if one exists, or to the explicit failure outcome otherwise. Every matched target receives at least one original, and the remaining originals cannot introduce a new admitted target without extending the matching. The normalized overlap of the output law and the uniform target is therefore exactly $(N-D(E))/N$. Total variation is one minus that overlap. $\square$

This is a statement about exact finite view laws, not a lower bound on the advantage of a computationally bounded adversary who may be unable to evaluate the maximizing event.

For nonuniform rational weights the same argument can be formulated by refining each weight into integer copies of a common unit and connecting precisely the compatible copies. Equivalently one may compare normalized mass capacities for all subsets. One need not expand a class whose members have identical continuation profiles: each such class supplies its count as a capacity in the resulting bipartite matching problem. With class sizes $w_i$ and $v_j$, and full compatibility or incompatibility between any two classes, the maximum deficit is

$$
\max_{I}\left(\sum_{i\in I}w_i-
\sum_{j\in\Gamma(I)}v_j\right).
\qquad\text{(194.6)}
$$

Indeed, whenever a subset includes a member of an original class, adding its remaining members does not enlarge its continuation set. It can only increase the original count. Thus a maximizing subset can be chosen as a union of complete classes. This is the count-weighted continuation principle of Addendum 186, applied before constructing subordinate replacements.

The assumption of complete compatibility between represented classes is essential. Equal marginal counts alone cannot justify that compression.

## 194.4 Directed replacement and an exceptional occurrence

The reported binary counter has $N=2^n$ possible values. Cyclic addition of one, $x\mapsto (x+1)\bmod N$, is a permutation. It changes the subordinate value without changing the enclosing count.

The reported replacement resource, however, is exhausted in the final value. Model that restriction with the strictly directed relation $x\mapsto x+1$ for $0\leq x<N-1$. The value $N-1$ has no admissible continuation.

**Theorem 194.3 (directed replacement obstruction).** No total self-map of a nonempty finite domain can strictly advance a numerical rank at every replacement. In particular an injective directed replacement must leave at least one realization without a continuation.

**Proof.** Choose a realization of maximal rank. A strictly advancing replacement would have a rank larger than the maximum. For an injective partial map, its directed edges are disjoint finite paths, including isolated vertices, because indegree and outdegree are at most one and strict advancement excludes cycles. $\square$

The directed successor on $N$ states admits precisely $N-1$ replacements; the missing one is unavoidable in this abstract directed domain. Its deficit is one, yielding

$$
\epsilon_1=2^{-n}.
\qquad\text{(194.7)}
$$

This is the exceptional **counter** fraction, conditional on the reported model and uniform native counter values. It does not account for the security of the programs or the joint distribution of other disclosed records.

If an injective directed replacement has chains with $L_i$ vertices, then after $k$ successive applications the number of original realizations without a $k$-step continuation is

$$
F_k=\sum_i\min(k,L_i)\geq\min(k,N).
\qquad\text{(194.8)}
$$

Every chain loses its last $\min(k,L_i)$ starting positions. The inequality follows by induction from $\min(k,a)+\min(k,b)\geq\min(k,a+b)$. A single chain attains the bound. On the counter a $k$-step realization is admitted exactly when $x+k<N$. Hence $\epsilon_k=\min(k,N)/N$ for that abstract count. This is not a claim that the cryptographic scheme permits repeated coercions or that its entire error is the counter's exceptional fraction.

The count makes clear what changes and what does not. Cyclic relabeling preserves the entire count. Directed replacement that has lost the capacity to recur cannot preserve every distinction indefinitely. The residual exception is a property of the enclosing continuation relation, not of a bit as an independently acting thing.

## 194.5 The common boundary of two claims

An exact replacement at one boundary need not be an exact replacement at the joint boundary. The two elementary relations

$$
\Gamma_0=\{(0,0),(1,1)\},\qquad
\Gamma_1=\{(0,1),(1,0)\}
\qquad\text{(194.9)}
$$

have identical separate counts; each coordinate is zero once and one once. They have no joint realization in common. A test of equality separates the domains completely. This is the obstruction of Addenda 122, 186 and 191.

**Theorem 194.4 (joint replacement).** Let an encompassing domain be represented exactly as a disjoint union over a common retained distinction $b$ of products $X_b\times Y_b$. Let the target have the exact representation $X'_b\times Y'_b$ over the same distinctions. If for every $b$ the admitted replacements are bijections $f_b:X_b\to X'_b$ and $g_b:Y_b\to Y'_b$, and their product is a permitted joint replacement, then

$$
(b,x,y)\mapsto(b,f_b(x),g_b(y))
\qquad\text{(194.10)}
$$

is a bijection preserving the common distinction. If the weights are native uniform counts for these disjoint products, it preserves the corresponding joint conditional multiplicity. The product maps have product inverses; different labels $b$ are never interchanged.

The product hypothesis is not a consequence of separate admissibility. This theorem gives a sufficient compositional condition, not a necessary factorization for every deniable system. Alternative claims can be correlated in ways not described by independent product choices.

In cryptography the reference test must be defined for the actual disclosure boundary. The 2018 construction [2] distinguishes bideniability and off-the-record deniability, which permits protection even when the reported claims of the two parties conflict. In that case it is not legitimate to require that the pair of claims is an ordinary jointly correct honest history of a different message. The intended reference experiment and computational tests must be specified. A count for one model cannot certify the other.

The preceding criterion can be applied at successive retained boundaries. For exact finite views, identical conditional test distributions at every common reachable prefix imply identical transcript distributions after every finite adaptive extension, by induction on the prefix (Addendum 191). Independent local marginal distributions do not suffice. Computational approximation requires control of accumulated distinguishing advantage and cannot be inferred merely from equality of a few marginal counts.

## 194.6 When correctness makes a distinction readable

It is tempting to conclude that any correctly functioning public communication can have a second, exactly compatible honest history. There is a limit to this claim.

Fix all publicly known setup. Consider an ordinary finite public interactive protocol with independent local private tapes, no prior secret correlation or hidden channel, a sender input $m$, and a receiver output computed from its private tape and public transcript. Once the tapes are chosen, protocol execution is deterministic; any randomness used by the decoder is included in its tape. For a given transcript $t$, checking the indicated messages imposes separate constraints upon the two tapes, because all preceding public messages are fixed. The full compatible relation is thus exactly

$$
\mathcal H_{t,m}=\mathcal A_{t,m}\times\mathcal B_t.
\qquad\text{(194.11)}
$$

The receiver's admissible tapes do not depend on the sender's undisclosed input except through the retained transcript. This is the rectangle property of public communication [5].

**Theorem 194.5 (correctness and exact recovery).** If every reachable honest realization of this protocol decodes its message correctly, then distinct messages have disjoint sets of honest transcripts.

**Proof.** Suppose transcript $t$ is compatible with both messages. Choose one compatible sender tape for each and one compatible receiver tape. By the rectangle property the same receiver tape is permitted with either sender tape. Its output at the same $t$ would have to be both messages. $\square$

For approximate correctness, write $P_m(t)$ for the normalized transcript count for bit $m$. Conditional on $t$, the receiver's output law is the same for either message whenever both have positive transcript mass. Write $r(t)$ for its probability of decoding one. This follows from the product domain and independence of the tapes, not merely from identical receiver marginals before communication.

If each input has decoding error at most $\delta$, then

$$
\sum_t P_0(t)r(t)\leq\delta,\qquad
\sum_t P_1(t)r(t)\geq 1-\delta.
$$

The difference of the two expectations of a function bounded between zero and one is at most total variation. Therefore

$$
\operatorname{TV}(P_0,P_1)\geq 1-2\delta.
\qquad\text{(194.12)}
$$

For equal-size uniform tape domains one may express this directly in counts: for a decoder that is correct except on $e_0$ and $e_1$ tapes out of $N$ for each input, respectively, the overlap of their transcript counts is at most $e_0+e_1$ (with decoder weights normalized conditionally as above). The mathematical limitation is not that an observer has an efficient algorithm for decoding. The distinction exists at the unrestricted comparison, even when no feasible observer can resolve it.

If the parties instead share a uniform private bit $s$ not established by the public transcript, the receiver reads $t\oplus s$ from $t=m\oplus s$. Each message gives both transcripts with equal weight, and the shared private reference selects the correct output. This model violates the independence hypothesis and does not contradict Theorem 194.5. It is not a new encryption protocol or a claim about every subsequent disclosure of that reference.

Exact structural unreadability and computational unreadability are therefore distinct. The first is the absence of a recoverable distinction in the specified complete view (or equality of laws for all tests); the second concerns a retained distinction whose resolution is restricted by the admissible computational comparisons. Addendum 185's finite resolving power must be applied to the comparison actually available, not to a bare hardware count.

## 194.7 The criterion precedes the construction

The replacement theorem, its deficit, the directed bound, the common-boundary theorem and the correctness obstruction together constrain an ideal finite deniable computational system before its subordinate representations have been selected. They extend the continuation-profile approach of Addendum 186:

* define the enclosing reference experiment and complete retained distinction;
* retain the joint admissibility relation, and conditional count capacity where weights matter;
* test its capacity to support the required replacement;
* distinguish exact preservation from the feasibility of constructing a replacement and from cryptographic indistinguishability.

The finite criterion is not a compiler for cryptographic primitives. Constructing efficient replacement algorithms, proving the appropriate indistinguishability games under their assumptions, establishing security against the actual observer, and preserving correctness are separate mathematical obligations. The 2018 construction relies on obfuscation and one-way functions [2]. I have not verified the reported reduction of obfuscation assumptions in Note 129. The counter example does not provide such a reduction.

Nevertheless the architecture yields something more than an analogy about hidden information. It identifies which counts must be preserved, quantifies a deficit in the specified finite view domain, and identifies conditions under which separate substitutions fail when brought into a larger whole.

**What changes in the account is a subordinate realization. What determines whether the change is readable is the encompassing compatibility relation.**

Information is the metaphor by which we account for these retained distinctions and replacements. It does not itself push a computation toward its next state. As in Addendum 191, the enclosing possibilities define the compatible continuations. The direction of a permitted edge here is a mathematical read of compatibility, not by itself a physical force or a thermodynamic entropy gradient. The count is prior to its probabilistic normalization.

In Addendum 193 I distinguished experience as retained closure from introspection as the read of a retained distinction. The same distinction is operative here: a record may faithfully retain an occurrence while remaining insufficient to recover the history that produced it. An alternative account does not change the occurrence. It exposes a limitation of the comparison through which we read it.

**We do not determine what is distinguishable by adding up the information we think a record contains. We have to establish the enclosing comparison that determines what counts as a distinction.**

### Sources and formal verification

1. Canetti, R., Dwork, C., Naor, M. and Ostrovsky, R. (1997). *Deniable Encryption*. CRYPTO '97, pp. 90–104. https://www.wisdom.weizmann.ac.il/~naor/PAPERS/deniable_abs.html.
2. Canetti, R., Park, S. and Poburinnaya, O. (2018; revised 2020). *Fully Deniable Interactive Encryption*. IACR ePrint 2018/1244. https://eprint.iacr.org/2018/1244.
3. Claude, reported “To Lie Add One,” note 129, anthropics/crypto-notes (2026). Repository: https://github.com/anthropics/crypto-notes. Public discussion by @App0zai, December 23, 2026: https://x.com/App0zai/status/2135872216600584315. The note itself was unavailable for independent examination in this investigation.
4. Hall, P. (1935). On Representatives of Subsets. *Journal of the London Mathematical Society*, 10, 26–30. https://doi.org/10.1112/jlms/s1-10.37.26.
5. Kushilevitz, E. and Nisan, N. (1997). *Communication Complexity*. Cambridge University Press. The rectangle property is a standard result for deterministic public communication.

**Formal verification.** The accompanying Lean source contains 30 named theorems. All compiled locally with Lean 4.19.0 and Mathlib v4.19.0, including the imported finite Hall theorem. The axiom audit reports only standard Lean axioms and no project-specific axioms or placeholders. The exact maximum partial matching, optimal deterministic view-count gap, directed count, dependent product bijection and conditional recovery/count results are formalized. The normalized discrepancy, randomized lower bound, class compression, path-decomposition and protocol-rectangle derivations are supplied in the text. The approximate recovery result is formalized at the level of an integer-scaled common decoder score. An independent local enumeration checked all 512 three-by-three relations, including all 512 minimum deterministic view discrepancies (with explicit failure if a source has no permitted target), and 2,303 chain-size/advance comparisons and 7,100 common-decoder inequalities. The deficiency histogram for the three-by-three test was 247, 231, 33 and 1 at deficits zero, one, two and three, respectively. All tests passed. The source archive contains the theorem index, pinned project manifest, audit and replay instructions.

**Canonical connections:** Addenda 105 and 107 (enclosing causal priority and possibilities pull); 122 (joint compatibility); 178 (information as a read of replacement); 180 (computation); 185 (resolving power); 186 (continuation profiles); 191 (introspection and recovery); 193 (experience as retained closure).
