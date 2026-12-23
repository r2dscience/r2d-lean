---
r2d_id: "addendum-191"
title: "R²D Addendum 191 — Information Does Not Push"
subtitle: "Enclosing compatibility and the mathematical limits of introspection"
source_type: "addendum"
authority: "addendum"
primitive_authority: false
addendum: 191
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

**Possibilities pull. Entropy pulls. Neither probabilities nor information push.**

A voltage pulse opens a valve between two reservoirs. I can reverse the pressure difference between the reservoirs without changing the voltage pulse. The same pulse now permits water to flow in the opposite direction. Nothing in the pulse has changed. What I describe as the information carried by the pulse acquires its operative meaning from the enclosing relationship.

The valve is a subordinate realization of the opening. The pressure difference establishes the direction of the flow. In R²D the direction of realization is organized by the enclosing compatibility and multiplicities, subject to the relevant sustaining and retaining constraints. My reading of the opening as an instruction to move water does not add another organizing cause.

Addendum 107 distinguished possibility from probability. Addendum 178 distinguished recursive replacement from information. In this addendum I apply both distinctions to a computational system that attempts to survey the relationships organizing its own operation. I construct two enclosing organizations whose complete admissible realization domains are disjoint, yet whose every permitted subordinate comparison gives exactly the same count. The two organizations require opposite continuations of the same retained representation.

The limitation is not the speed of the computation or the number of its paths. It is the absence of an enclosing distinction in the comparison that defines what the system can read.

## 191.1 What the signal does not determine

Consider a pump whose valve receives a voltage pulse. I can describe the pulse, recover its amplitude and duration, identify the circuit that produced it, and retain a detailed account of the electrical changes it realizes. None of those records, by themselves, specifies the pressure difference across the valve.

The electrical event can participate in three different physical outcomes: flow in one direction, flow in the opposite direction, or no net flow. I must make an additional comparison to identify the direction. The enclosing condition is not a feature of the pulse concealed by insufficient electrical resolution.

A measurement can preserve a distinction required for a given use. It does not thereby define the use. Addendum 178 makes this precise by comparing records that preserve the same numerical information but differ in whether they preserve the pairing needed for a measurement of work or the choice of a preparation. The physical relationship sets the requirement on the reading.

This is also the distinction between counting *ones* and counting **One**. An enclosing relationship identifies the subordinate realizations that count as the same operation. In recursive replacement, those alternative realizations may differ at their own boundary while counting as one at the enclosing boundary. We need not retain the identities of all the ones to register One.

The fact that a subsequent realization depends on a signal does not confer on the signal independent ownership of that compatibility. The phrase *information flows* can be an economical description of physical and computational dependencies. The inversion occurs when we treat the represented distinction as a substance that creates the relationship in which it is read.

## 191.2 Two enclosing counts

I use the eight-switch comparison of Addendum 174. Each switch has two distinguishable positions, off and on. I identify an admissible complete arrangement in two ways.

In the first enclosure an even number of switches must be on. In the second an odd number must be on. Write a complete arrangement as a binary word $x=(x_1,\ldots,x_n)$, where $n=8$ for this example. Let $b=0$ denote the even enclosure and $b=1$ the odd enclosure. Define the native compatible domain

$$
\mathcal C_b=\left\{x\in\{0,1\}^n:\bigoplus_{i=1}^n x_i=b\right\}.
\qquad\text{(191.1)}
$$

Here $\oplus$ is addition modulo two. The enclosure defines which joint arrangements count as a completed realization of its relation; no sequence of switch changes is needed to define either domain.

The two domains each contain $2^{n-1}$ arrangements for $n\geq1$. They have no complete arrangement in common. For eight switches there are 128 ways to realize each enclosing identity.

Now I give the observer access to any proper subset of the switches. Let $p$ be a partial assignment specifying $k$ of the $n$ positions. It leaves $m=n-k$ positions unresolved. The multiplicity of realizations compatible with both the reading and the enclosure is

$$
M_b(p)=\#\{x\in\mathcal C_b:x|_{\operatorname{dom}p}=p\}.
\qquad\text{(191.2)}
$$

If at least one position is unresolved, I may assign $m-1$ of the unresolved switches arbitrarily. The final switch is uniquely fixed by the enclosing parity. Therefore

$$
M_0(p)=M_1(p)=2^{m-1},\qquad m\geq1.
\qquad\text{(191.3)}
$$

This is an equality of native multiplicities before their normalization. In particular, every seven-switch reading of the eight-switch arrangement has exactly one completion in either enclosure.

| Enclosing comparison | Even | Odd |
|:---|---:|---:|
| Complete realizations | 128 | 128 |
| Readings of any specified seven switches | 128 | 128 |
| Completions of each such reading | 1 | 1 |
| Common complete realizations | 0 | 0 |

**Every proper count projection agrees, while the complete compatibility relations disagree everywhere.** The numerical multiplicities of those projections are exact. Their equality is not evidence that the joint enclosing relationship is the same.

## 191.3 The complete subordinate survey

Suppose I know not merely one partial reading but the entire function $p\mapsto M_b(p)$ on all proper partial assignments. I can compare every value, retain every count, and process the entire table repeatedly. Equation (191.3) establishes that this complete proper-read profile is identical in the two enclosures.

There is a further result. Assume only that each assignment to all but one coordinate admits exactly one of the two possible completions, for every choice of omitted coordinate. Represent a candidate enclosing domain by its membership function $f$ on the vertices of the binary cube.

Each edge of the cube joins two assignments that differ in exactly one coordinate. The completion requirement admits exactly one endpoint of each edge. Thus $f$ must alternate along every edge. Beginning with the all-off vertex $0$, invert membership once for each switch turned on. Every vertex is reached by such a finite sequence, and the parity of the number of inversions is fixed by its set of on switches. Consequently

$$
f(x)=f(0)\oplus\bigoplus_{i=1}^n x_i.
\qquad\text{(191.4)}
$$

Both choices for $f(0)$ satisfy the requirement. These are exactly the even and odd domains of (191.1). For $n\geq1$ the observer can reconstruct the class of two candidate enclosing relationships from the complete proper-count profile, but cannot identify which relationship actually organizes the compatible realizations.

One additional comparison is sufficient: establish whether the all-off arrangement is admissible. This is a comparison of enclosing compatibility, not a further arithmetic operation on the proper-read profile. The all-off comparison may be implemented by an externally supplied reference, a joint observation, or a test of closure. Any implementation must preserve the distinction between the two enclosures.

The count of the unresolved alternatives is two. Describing their distinction as one bit is a valid subsequent normalization. The bit does not create the two alternatives or define the comparison that distinguishes them.

## 191.4 The direction of the continuation

I return to a seven-switch reading $p$ and allow the observer to choose the position of the eighth switch, here denoted $a$. Let $\pi(p)$ be the parity of the seven switches. The eighth switch that completes the enclosing relation is

$$
a_b(p)=b\oplus\pi(p).
\qquad\text{(191.5)}
$$

The two enclosing relations require opposite values of the eighth switch for every reading:

$$
a_0(p)=1-a_1(p).
\qquad\text{(191.6)}
$$

To distinguish the directional relationship from the probability assigned to a movement, count the two allowable continuations, with $N_b(p,a)$ equal to one if the proposed completion is admissible and zero otherwise. Then

$$
D_b(p)=N_b(p,1)-N_b(p,0),
\qquad\text{(191.7)}
$$

and

$$
D_0(p)=-D_1(p),\qquad D_b(p)\in\{-1,1\}.
\qquad\text{(191.8)}
$$

For a seven-switch reading with even parity, the even enclosure admits only off and the odd enclosure admits only on. For an odd reading the directions reverse.

There is no function of the seven-switch reading alone that chooses the correct completion in both enclosures. This is true for each particular reading, not merely on average over readings. There is also no completion common to the two candidate continuation sets. In the language of Addenda 123, 178 and 186, the complete continuation profiles are different, and their intersection at this decision is empty.

Here the direction refers to a direction of admissible completion, not an independently derived mechanical force or a claim that an actual switch moves of its own accord. It is an exact finite demonstration of the dependency in Addendum 107. The enclosing relationship selects the compatible continuation; the subordinate representation can be held fixed while that direction reverses. A physical application of the count requires the native rate, retention and constraint relations appropriate to the system.

## 191.5 Why more computation does not resolve the distinction

Let $E$ be a specified family of candidate enclosing organizations. Let $R(e)$ denote the complete record readable to the computation when the organization is $e$, including any stored reference, configuration or other distinction it can use. Let $C(e)$ denote the enclosing compatibility relationship to be reconstructed. We ask whether there is a recovery function $F$ on the reachable records for which

$$
F(R(e))=C(e)\quad\text{for every }e\in E.
\qquad\text{(191.9)}
$$

Such a function exists exactly when

$$
R(e_1)=R(e_2)\;\Longrightarrow\;C(e_1)=C(e_2).
\qquad\text{(191.10)}
$$

Necessity follows by applying $F$ to equal records. For sufficiency, define $F$ on each reachable record as the compatibility of any enclosure producing that record. Condition (191.10) makes the definition independent of the choice. This is a reconstruction criterion, not a claim that an efficient algorithm always exists.

If two enclosures give the same record but require different compatibility relations, further deterministic processing of that record produces equal results in both cases. The same is true of randomized processing conditional on identical randomness, or in distribution when the randomness has the same law and provides no additional enclosing distinction.

Consider adaptive interrogation. A deterministic experiment can choose the next comparison using its retained transcript. If every accessible update is identical for two enclosures on shared reached states, induction shows that their retained transcripts agree at every finite step. No extension of that protocol distinguishes the enclosures.

For the switch model, we can also compare the counts of possible experiment transcripts. Suppose each fresh arrangement is drawn uniformly from its native parity domain. A protocol may adaptively choose which positions to read and when to stop, but it may not obtain all $n$ distinct positions of any one arrangement or obtain a response revealing success of a proposed full closure. Conditional on any fixed independent random seed, a particular consistent transcript within an episode specifies a proper partial assignment. Every compatible completion of this assignment reproduces the transcript, because decisions are functions only of the observed prefix. Equation (191.3) counts that transcript's compatible arrangements identically in both domains. For independent fresh episodes, the product of the corresponding counts is also identical. Division by the common number of possible arrangements gives equal transcript laws. No assumption of probabilities as organizing causes enters the count.

The boundary on a single arrangement matters. If the observer first reads seven positions and then reads the previously omitted eighth position of that same arrangement, it has constituted a new joint comparison. The result cannot be attributed to internal processing of the earlier record.

**An indefinitely long subordinate survey need not become an enclosing survey.**

## 191.6 The transformer

In a transformer, a common attention operation reads a query $Q$ against keys $K$ and uses the resulting weights to combine values $V$ [1]:

$$
A(Q,K,V)=\operatorname{softmax}\!\left(\frac{QK^\top}{\sqrt{d_k}}\right)V.
\qquad\text{(191.11)}
$$

The values can be held fixed while the comparison with the keys changes. For example, take single-dimensional keys and values $K=(1,-1)^\top$ and $V=(1,-1)^\top$, with query $q$. The output is

$$
A(q)=\frac{e^q-e^{-q}}{e^q+e^{-q}}=\tanh q.
\qquad\text{(191.12)}
$$

Replacing $q$ by $-q$ reverses the output without changing the stored values. Their presence is a condition of the computation; their presence alone does not define the read.

I can describe the residual stream and the key/value cache as pathways along which representations are made available to later calculations. These descriptions are useful accounts of computational dependency. The causal inversion would be to treat the representations as independently creating the enclosing compatibility that gives the computation its operative meaning. The same inversion occurs when a probability assigned to a token is claimed to act as an independent cause of its selection.

The query and weights here are themselves realized quantities in the network. I have not identified the query with a physical entropic force, the softmax weights with native R²D multiplicities, or the output with thermodynamic work. The attention example illustrates the dependence of a read on a comparison. Establishing a physical mapping of R²D to a particular computing device requires identifying its actual enclosing count and sustaining relations.

The number of computational paths through a transformer can be large. A simplified grid with $m$ horizontal and $n$ vertical unit steps has $\binom{m+n}{n}$ monotone paths. This is not in general an exact path count for the transformer graph, whose attention edges can span positions. More importantly, even an exact combinatorial count of paths does not count independently retained histories.

If several histories give the same complete available record, the next internal computation cannot identify which of them occurred from that record alone. Multiplicity is a count of alternative realizations; resolution is a count of distinctions that remain readable. An increase in the first need not increase the second. R²D does not require a separate record of every one to count **One**.

## 191.7 What it means to introspect

A transformer can read retained distinctions from earlier computations. Experiments intervening on model activations have supplied evidence that some language models can report certain internal representations, with limited reliability and context dependence [2]. This is a legitimate investigation of a system's functional access to its own records.

There is a different claim: that the system can reconstruct the enclosing compatibility giving those records their meaning through a survey confined to those records. Equation (191.10) is the condition for that claim. The two parity enclosures demonstrate that it does not follow from internal access, extensive memory, or repeated computation. Having every proper count of one's own realizations is not sufficient to identify the enclosing relation.

The distinction applies to a single transformer or to multiple transformers whose exchanges are all functions of the same accessible record. A second transformer does not, merely by being a second transformer, supply a missing distinction. A comparison that makes the missing distinction readable can be implemented within or outside a particular device; what matters is the comparison boundary, not a hardware count. A system with a sufficiently preserved independently established reference may correctly recover a specified enclosing relationship. That possibility is consistent with the theorem.

Addendum 88 introduced experience as sustained closure at a specified boundary as an additional postulate and distinguished experience from the retained surveys of experience. Addenda 126 and 127 extended this distinction to conscious agency and the finite readability of a controller. A model that surveys human accounts of experience can become extraordinarily competent at using those accounts without thereby establishing that it realizes the same enclosing conditions as a human. These mathematical results constrain what can be inferred from self-reports; they do not prove the presence or absence of phenomenal experience in every machine.

The same distinction constrains human introspection. A person can recover the distinctions retained in a record of an encounter. A new measurement can distinguish physical possibilities that every previous record leaves equivalent. We need not assume that the brain contains an exhaustive representation of the physical enclosure that sustains it to explain why a new experiment can teach us something.

## 191.8 Information does not push

An observer requires a count of alternatives before assigning probabilities to them. A subsequent reading requires a relationship before we can say which distinction it preserves. In neither case does the description create the relationship.

In R²D, the enclosing native multiplicity supplies directional possible-count support under the relevant sustaining or retaining constraints. This is the sense in which possibilities pull and entropy pulls. Entropy is a read of that count, and not an additional entity acting upon subordinate degrees of freedom. The count difference in (191.8) is deliberately a finite compatibility example, not a derivation of a thermodynamic entropy gradient.

Subordinate physical events realize the possible continuations. Our symbols, probabilities and information descriptions account for them. The observation that a symbol participates in a physical event does not turn the symbol into the organizing cause of the enclosing relationship.

**A system cannot necessarily discover the possibilities that organize it by reading the realizations it has recorded.** What it can discover depends on the enclosing distinctions that its comparisons preserve.

The recovery of a missing distinction requires a comparison that makes it readable. This is why a computation that reproduces our representations does not by that achievement enclose the world that we are attempting to understand.

### Sources and formal verification

The Lean companion formalizes the finite mathematical results independently of the proposed physical interpretation. It uses Boolean words of arbitrary finite dimension, recursive partial assignments, and exact enumeration of the admissible completions, with no sampling hypotheses needed for equations (191.1)–(191.8). The separate transcript result uses product counts for independent fresh episodes; the prose explains the conditions under which a deterministic adaptive protocol has such a leaf pattern. The reconstruction and repeated-update results are general. The 33 named theorems compiled locally with Lean 4.19.0 (standard library only). The axiom audit contains only standard Lean axioms and no project-specific axioms. Independent enumeration checked all 6,305 proper partial patterns in the eight-switch example, as well as the opposite completions and both edge classifications. The [Lean source](../R2D191.lean), [theorem index](../Index.md), and [local verification record](../Verification.txt) accompany this approved text.

**Canonical connections:** Addendum 105 (the observational inversion); Addendum 107 (possibilities pull; probabilities do not push); Addendum 88 (sustained closure and recursive surveying); Addenda 123, 126 and 127 (enclosing possibility, controllers and agency); Addendum 174 (eight-switch readability); Addendum 178 (information and recursive replacement); Addenda 180–181 (computation and simulation); Addenda 185–186 (finite resolving power and continuation profiles).

1. Vaswani, A., et al. (2017). Attention Is All You Need. *Advances in Neural Information Processing Systems 30*. https://arxiv.org/abs/1706.03762.
2. Lindsey, J. (2026). Emergent Introspective Awareness in Large Language Models. https://arxiv.org/abs/2601.01828. See also the research account https://transformer-circuits.pub/2025/introspection/index.html.
3. The prompting discussion is the public transformer-architecture post by @repligate, September 3–10, 2025, https://x.com/repligate/status/1965960676104712451/history. The conceptual analysis addresses the supplied account, not an attribution of an explicit physical causal doctrine to its author.
