# R²D Addenda 243 and 244

Josh E. Baker · December 29, 2026 · Lean 4.19.0

**[243 · Enclosing Multiplicity in Quantum Gravity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-243-enclosing-multiplicity-in-quantum-gravity.md)** · [Text at verification](text/addendum-243-enclosing-multiplicity-in-quantum-gravity.md)

Witten’s example gives identical positive level counts with two different numbers of weight-two primaries. The complete positive cycle table misses exactly the constant coefficient within the stated family. Feynman’s interference rule provides a separate clock test. If the observer can track the quantum periods and the local closures, reading the gravitational recurrence is equivalent to reading the number of gravitational occurrences per period.

**[244 · The Ontological Priority of Enclosing Multiplicity](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-244-the-ontological-priority-of-enclosing-multiplicity.md)** · [Text at verification](text/addendum-244-the-ontological-priority-of-enclosing-multiplicity.md)

Two classifications agree on all readings of a recurrent history and on the multiplicity of each state. Keeping the allowed extensions fixed, the two classifications give opposite directions of enclosing possibility. One substitution distinguishes them.

[Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Audit](verification/axioms.txt) · [Clean build](verification/clean-run.txt) · [Finite checks](verification/examples.txt) · [Checksums](SHA256SUMS)

## What Lean checks

The project has 102 named theorems for 243, 33 for 244 and 22 reused from 241. The counts include supporting lemmas. The [audit](lean/Audit.lean) checks all nine modules, including automatically generated theorems, against the allowed standard axioms `propext`, `Quot.sound` and `Classical.choice`.

The [proof guide](PROOFS.md) states the analytic and combinatorial inputs to the spectrum and cycle arguments. The proofs distinguish these hypotheses from verified implications. They neither select a theory of gravity from counting alone nor decide historical priority.

## Reproduce the verification

Use Python 3.10 or later with assertions enabled and the [pinned Lean toolchain](lean/lean-toolchain) including Lake. The Lean distribution supplies all imports. No additional packages are required. Run from this directory.

~~~sh
python3 verify.py --numerical
~~~

The verifier checks file hashes, copies the sources to a clean temporary directory and builds with warnings treated as errors. It checks the full dependency report and the [named theorem inventory](verification/theorems.csv). The numerical option also runs [independent checks](checks/reproduce.py) using the Python standard library. A successful run ends with **PASS**. The [record](verification/clean-run.txt) captures the clean run before the checksum manifest was written.

For a Lean-only check, use the following commands.

~~~sh
cd lean
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
~~~

## Provenance

The manuscripts preserve the approved texts at verification. The canon maintains their editable masters. Earlier canon references use the [pre-promotion snapshot](https://github.com/r2dscience/r2d-canon-publication/tree/1665795077e7f4c7c4d4bc11a516926e85a5fd98). The [readability module](lean/R2D243/Readability.lean) is unchanged from [Addendum 241](https://github.com/r2dscience/r2d-lean/blob/607a51772607d5fb50c92d391a8e132f1472402a/Addenda239-241/lean/Readability.lean), Git blob `3c4ddd6fcd82fa638e7fa5e2e9c77169a6c74af7`.

R²D canon by Josh E. Baker and Julie A. Ellsworth. Manuscripts and formalization by Josh E. Baker. [Rights notice](LICENSE).
