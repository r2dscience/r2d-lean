# R²D Formal Foundations — Addendum 186 companion

**Enclosing Compatibility Before Compositional Design.** Author-approved, December 22, 2026. Standalone Lean 4.19.0 project compatible with Mathlib v4.19.0, published as a standalone Addendum186 directory in the R²D Lean repository.

## Start here

- [Approved addendum source snapshot](text/addendum-186-enclosing-compatibility-before-compositional-design.md)
- [Proofs by section](Theorems.md), [all 805 named theorem declarations](Index.md), [verification](Verification.txt)
- Five core modules implement general relational composition and boundary sufficiency, finite native count and weighted composition, explicit finite bamboo fibers, bilayer elimination, and finite sign rule soundness.
- Fifteen certificate modules contain 375 finite replay checks and 375 corresponding exclusion proofs (25 per file); certificate comments identify the exact archived sequence.
- Research evidence and reproductions are provided in `research/` as the three original checkpoints. Their original license and model snapshot provenance are retained inside the archives.

## Verify locally

With previously installed Lean 4.19.0 and a **locally built** matching Mathlib v4.19.0, use:

```sh
MATHLIB_HOME=/path/to/mathlib LEAN_BIN=/path/to/lean JOBS=2 ./verify_local.sh
```

This uses only local source and dependency oleans; it rebuilds the core modules and certificate modules, imports the root, and audits every named theorem. It has no network or agent calls. The script overwrites the receipts with the fresh run. The original plain-text verification/audit records are included.

The Lake project files also specify the matching mathlib revision for an ordinary Lean project setup. With dependencies already installed locally, `lake build` followed by `lake env lean Audit.lean` is the conventional workflow. The verification supplied here was the direct local Lean invocation, not a fresh Lake dependency resolution. Do not fetch dependencies if operating under a local-only research constraint.

## Scope and provenance

The Lean project verifies the stated mathematical implications. The entire JSON/model-to-SMT/sign-rule translation and Python elimination compiler are not formalized; tests on those encodings are recorded separately. Absent archived witnesses are not proof of impossibility. The experimental comparison is with a reconstructed constraint solver, not end-to-end production FormalGen. No universal performance claim is made. The addendum and checkpoints distinguish native counts from solver variable/constraint counts.

FormalGen: Lee Marom and Markus J. Buehler, https://arxiv.org/abs/2611.41809 and https://github.com/lamm-mit/FormalGen . Source snapshot revision recorded in the original research checkpoints: 270a09927bb91dbad93856980f4d0db177644c81. Third-party FormalGen source material retained in the research archives is covered by its original Apache-2.0 license notices; those notices are included in the archives. R²D canon basis: Part I, revision September 25, 2026, and Addenda 105, 120, 122, 152, 172, 177, 180, 182, 184, 185.
