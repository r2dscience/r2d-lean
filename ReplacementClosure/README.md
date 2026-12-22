# R²D Formal Foundations

## Recursive replacement and the limit of successive distinctions

Lean research companion · 22 December 2026  
Software by Josh E. Baker · Canon by Josh E. Baker and Julie A. Ellsworth  
All rights reserved. See [LICENSE](LICENSE).

[Read the proof guide](Results.md) · [Find a theorem](Theorems.md) · [Check the build](Verification.txt)

The [four cycles in Addendum 171](R2DProofs/CycleCuts.lean) show how the enclosing cycle can distinguish positions with identical prior readings. The [general criterion](R2DProofs/ReplacementClosure.lean) identifies when a finite classification suffices for every declared continuation. The [finite cycles example](R2DProofs/IndividualCycles.lean) shows why resolving each position individually does not imply a uniform bound.

[Results.md](Results.md) gives the argument and scope. [Theorems.md](Theorems.md) indexes 142 public statements in 13 new modules. [R2DProofs.lean](R2DProofs.lean) imports the project. The result counts include supporting lemmas and counterexamples.

### Reading the proofs

| Result | Module and entry point |
|---|---|
| Agreement, disagreement and source identity | [PeerTests](R2DProofs/PeerTests.lean) · nested, peer_lost, extension_iff |
| Changing native domains | [NativeContexts](R2DProofs/NativeContexts.lean) · exact, ratio, covered, chain_loss |
| Conserved counts and preserved ratios | [ConservedSplits](R2DProofs/ConservedSplits.lean) · conserved_iff, exponential, finite_weights |
| The 20 positions in Addendum 171 | [CycleCuts](R2DProofs/CycleCuts.lean) · distinct_counts, first_stable |
| The stopping criterion for counted continuations | [CountedContext](R2DProofs/CountedContext.lean) · no_first_split, complete_iff, exhaustion_iff |
| The coarsest adequate classification | [LocalComparisons](R2DProofs/LocalComparisons.lean) · coarsest |
| The bound on refinement rounds | [RefinementLimit](R2DProofs/RefinementLimit.lean) · deadline, budget |
| Repeated marks with interchangeable realizations | [RepeatedMark](R2DProofs/RepeatedMark.lean) · window, no_source |
| Finite cycles of unbounded period | [FiniteCycles](R2DProofs/FiniteCycles.lean) · returns, fixed_period, unending |
| Individual and uniform resolution | [CompatibleLimits](R2DProofs/CompatibleLimits.lean) · criterion |
| Compatible classes with no common representative | [IndividualCycles](R2DProofs/IndividualCycles.lean) · two_marks, missing |
| Why admitting every compatible chain is insufficient | [AllPatterns](R2DProofs/AllPatterns.lean) · complete, open_at |
| The equivalent conditions | [ReplacementClosure](R2DProofs/ReplacementClosure.lean) · closure_iff, counts_iff, native_weights |

### Reproduction

This directory is a standalone Lake project. Install Lean via Elan, Git and Python 3.10 or later. From the repository root run

```sh
python3 ReplacementClosure/verify.py --get-cache
```

Omit `--get-cache` when the pinned dependencies are already available. The script builds both libraries, runs the examples, compares the audit with the saved output and checks each new theorem against its source link. [Verification.txt](Verification.txt) records the local build.

For direct use from this directory with dependencies in place, run

```sh
lake --wfail build R2DPartI R2DProofs
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

With GNU coreutils, run `sha256sum -c SHA256SUMS` in this directory to check the supplied files. The toolchain and manifest pin Lean and mathlib v4.19.0. Third-party dependencies and compiled objects are excluded.

[Tests.lean](Tests.lean) includes 13 application checks. [Audit.lean](Audit.lean) rejects project logical axioms and transitive proof dependencies outside propext, Quot.sound and Classical.choice. [audit.txt](audit.txt) includes the theorem audit for prior dependencies and generated helpers. The proof modules do not import either check.

### Source provenance

Boundary, Carry, Inherited and StableReading are unchanged from the [Part I project](https://github.com/r2dscience/r2d-lean/tree/b6661a5960643a1273def845899b61da5f7afc33/PartI). CarryCapacity, FixedRead, JointCapacity and Exhaustion are unchanged from the earlier boundary capacity study. All R²D modules required here are included. The four supporting R2DProofs modules contribute 36 earlier statements, counted separately from the 142 indexed here.

AI assisted with formalization, documentation and testing. The results concern the declared comparison domains. Identifying those domains in a physical system requires additional evidence.
