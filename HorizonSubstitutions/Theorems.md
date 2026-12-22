# Proof guide · What a surviving reading determines

[Project overview](README.md) · [All 215 named results](Index.md) · [Applications](Tests.lean) · [Verification](Verification.txt)

## Recovery after recursive replacement

Both families of replacements in [`both_directions`](R2DProofs/RecursivePairs.lean#L144) give each enclosing mark two representatives. One rule pairs representatives of the same color. The other pairs different colors. At depth ten each enclosing mark has 1,024 realizations. Knowing the depth suffices to recover the original color in the first family. The second leaves both colors possible. [`same_ratios`](R2DProofs/MultiplicityTest.lean#L116) shows what both families preserve. [`fixed_depth`](R2DProofs/NoReference.lean#L62) tests them against the two limit predicates.

A substitution that changes the answer while preserving every permitted reading prevents recovery. [`all_references_iff`](R2DProofs/ReplacementChains.lean#L109) gives the exact criterion when every invariant reference is allowed. A particular instrument can miss an invariant. For repeated comparisons, [`fixed_pair`](R2DProofs/PersistentLoss.lean#L20) requires one pair of realizations that agrees throughout.

Three complementary tests make the distinction precise.

- [`six`](R2DProofs/MultiplicityTest.lean#L96) rules out recovery in either direction between partitions of six realizations into groups of 3 and 3 versus 2 and 4. No grouping of whole classes works.
- [`triples`](R2DProofs/PairedCarry.lean#L87) compares two models with identical single and pair counts. The admitted triples differ. [`both_iff`](R2DProofs/JointSupport.lean#L110) counts when recovery fails in both directions on a shared domain.
- [`exact_test`](R2DProofs/StableTarget.lean#L79) characterizes which answers a finite record can preserve under a common advance. [`separates_end`](R2DProofs/StableTarget.lean#L120) gives the capacity needed to recognize a unique endpoint. [`sharp`](R2DProofs/CountRecovery.lean#L90) specifies when even a failed direct comparison determines the missing integer.

## Substitutions at a fixed observing boundary

Take four marks on an eight-position ring. Pool origins and count each ordered pair of values at each separation. [`at_lag`](R2DProofs/PairIntervals.lean#L66) shows why complementing the pattern preserves the complete pair table precisely at half filling. The patterns with marks at 0, 1, 2, 5 and at 3, 4, 6, 7 have largest gaps of three and four steps. A shared origin for three consecutive samples distinguishes the patterns.

For the enclosing comparison count groups of completed closures at one selected peer. [`all_iff`](R2DProofs/CutInvariant.lean#L39) proves that arbitrary regrouping preserves the record precisely when an empty group acts as the identity and processing a joined group agrees with processing the two parts in order. A signal at a group boundary can expose the grouping.

For positive subordinate interval $s$, enclosing interval $u$, middle completions per subordinate closure $q$ and enclosing occurrences per middle closure $r$, suppose the observer retains the end-to-end ratio

$$
Z=\frac{u/s}{qr}.
$$

At fixed $u$ and $q$, [`fixed`](R2DProofs/OuterComparison.lean#L28) proves that preserving this reading amounts to preserving $sr$. [`unfixed`](R2DProofs/OuterComparison.lean#L76) gives the test for variable references. Enclosing compatibility must independently admit the alternatives.

Let the middle interval and one ring step have magnitude $u$. Set $s=au$ for gap $a$, $q=1/n$ and $Z=n^2$. These are choices of the comparison. With $L$ middle completions and $E$ enclosing occurrences, $L=anE$. [`both`](R2DProofs/AdmittedCounts.lean#L61) gives the exact condition for both candidate counts to be positive integers. The middle count must be a multiple of $12n$. [`all_choices`](R2DProofs/ThreeLevels.lean#L141) compares all four pairings in the explicit construction.

Both imbalances start from the same middle observer. [`opposite`](R2DProofs/OppositeLimits.lean#L56) proves their opposite limits. For matched choices,

$$
H_Q=\ln(a/n),\qquad H_G=\ln(an),\qquad H_G-H_Q=\ln(n^2).
$$

The difference is shared at each scale. [`distinguish_both`](R2DProofs/OppositeLimits.lean#L87) shows that either separate imbalance would resolve the matched choice.

## Which observations preserve the exchange

[`exact`](R2DProofs/JointContinuations.lean#L52) tests the counts of ways to reach each next joint record for every permitted setting. [`paired`](R2DProofs/BridgeObserver.lean#L140) uses this condition with the two Part I horizon predicates. [`through_all`](R2DProofs/RepeatedBoundary.lean#L43) retains the full sequence of finite records under a prescribed common recurrence schedule. New cross-scale measurements require a new check.

The directed equation requires compensation in the enclosing coefficient. The occupancy example permits branch-dependent changes in directional possibility. [`occupancy_probe`](R2DProofs/ResponseProbe.lean#L85) and [`directed_probe`](R2DProofs/ResponseProbe.lean#L91) show what known additive changes would recover if those interventions were available. Physical applications require the actual compatible alternatives, calibrations and accessible comparisons.
