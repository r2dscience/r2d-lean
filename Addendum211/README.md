# R²D Addendum 211 — Retained Closure and the Readability of Consciousness

*Whose experience guides the next act?*  
Josh E. Baker · December 25, 2026 · Author-approved for canon publication

## Read the addendum

- [Authoritative text in the R²D canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-211-retained-closure-and-the-readability-of-consciousness.md) · [Manuscript at verification](text/addendum-211-retained-closure-and-the-readability-of-consciousness.md)
- [Proof index](PROOFS.md) for all 14 numbered theorems and six corollaries
- [Lean entry point](R2D211.lean), [regression examples](Tests.lean) and [audit commands](Audit.lean)
- [Build and test record](verification/run.txt) and [declaration dependencies](verification/axioms.txt)

Each of two tests succeeds at one of two crossings. Have they succeeded at the same crossing? Even after I restore the correspondence, an answer obtained under one record may fail under another. The addendum asks what an enclosing organization must retain, what its next comparison requires and what an investigator can read.

Sections 211.1–7 develop the crossing comparisons and count what separate reuse requires. Sections 211.8–12 locate a retained distinction and identify the questions a boundary comparison and an observer can answer in common. Sections 211.13–16 distinguish several limits on inquiry. The final two sections apply the comparison to animals, machines, collective records and nature as One.

## Verify the proofs

Use Lean and Lake 4.19.0 with the supplied toolchain file, and Python 3.10 or later with assertions enabled. Once the pinned Lean toolchain is installed, the proof project and independent checks require no network access or third-party packages. Run from this directory.

```sh
python3 verify.py
```

The script builds all 13 modules with warnings treated as errors, checks the 38 additional regression examples, audits the 126 distinct named theorem declarations and runs the independent finite checks. It also verifies the manuscript numbering. Passing `--record` writes a fresh pair of reports into the verification directory. Without that option the supplied axiom report is checked against the new output.

The Lean steps can also be run individually.

```sh
lake --wfail build R2D211
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The axiom report contains only the standard `propext`, `Classical.choice` and `Quot.sound` dependencies where required. The total of 126 includes supporting lemmas and finite examples. The text distinguishes the counting results from the interpretation of functional consciousness and leaves sentience open.

## Independent checks

[checks.py](checks.py) enumerates matches through six settings, binary routes, cue and record comparisons, and small response tables. [more_checks.py](more_checks.py) enumerates ordered pairs of partitions, checks the component count and binary refinements, tests reuse with singleton partners and enumerates all 65,536 response families at the four crossings of §211.6. Both use only the Python standard library.

The [license](LICENSE) reserves rights to the original work. External dependencies retain their respective licenses. SHA256SUMS covers all distributed files except itself.
