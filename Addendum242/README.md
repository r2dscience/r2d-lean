# R²D Addendum 242 — The Incompatibility of Quantum and Gravitational Readability

Josh E. Baker · 28 December 2026 · Author-approved for canon publication

[Canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md) · [Text at verification](text/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md)

## The result

A quantum comparison can count an enclosing return no observer has seen. Suppose two energy spacings count the enclosing and local cycles under one calibration. When the observed changes span equal numbers of occupations, even an unknown number of steps cancels. The ratio then recovers the directed recurrence. A gravitational readability horizon excludes this comparison for that observer.

If the step counts can differ, the observed positive ratio determines the directed recurrence exactly when the observer can determine the relative step count. Section 242.5 gives two histories with distinct recurrences and the same energy readings at every test. Section 242.8 connects this ambiguity to the mean multiplicity of recursive identification in Addendum 241.

[Incompatibility](lean/Horizon.lean) · [Two histories](lean/Comparison.lean) · [Joint reading](lean/Connection.lean) · [Verification record](verification/clean-run.txt)

## Reproduce the proofs

Use Python 3.10 or later with assertions enabled and the Lean 4.19.0 toolchain including Lake. All required Lean sources are included. The project uses the Lean distribution and its standard library. Once the toolchain is installed, the checks can run offline. From the unpacked project directory run

~~~sh
python3 verify.py --numerical
~~~

The command verifies the [checksums](SHA256SUMS), creates a clean temporary copy of the Lean sources, builds with warnings treated as errors, audits theorem dependencies and compares the named declarations with the [inventory](verification/theorems.csv). The last step independently reproduces the [finite checks](verification/examples.txt) with exact arithmetic. A successful run ends with **PASS**.

For a Lean-only check inside the project, run

~~~sh
cd lean
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [build log](verification/build.txt) and [full audit](verification/axioms.txt) record 67 named theorems in the six modules for 242, including 19 from the initial spacing investigation. Two unchanged modules from 241 supply another 34. The audit also examines Lean-generated declarations. Every theorem in the eight modules depends on at most propext, Quot.sound and Classical.choice. The audit rejects sorryAx and unexpected axioms.

## Sources and figures

The [canon snapshot](https://github.com/r2dscience/r2d-canon-publication/tree/292a2ca3ceee8a6962ac679f04bd7b90026c756c) fixes the references in the manuscript. The unchanged files [Readability.lean](lean/Readability.lean) and [Gains.lean](lean/Gains.lean) come from the [Addenda 239–241 proof project](https://github.com/r2dscience/r2d-lean/tree/beedd632551a0f31c8a2ea2f885f21a2ef05dacc/Addenda239-241/lean). Their Git blob IDs are 3c4ddd6fcd82fa638e7fa5e2e9c77169a6c74af7 and 77c4a71671f3a3885db9cde03a8c131dbbf4d385 respectively.

The [text](text/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md) and both figures preserve the approved manuscript at verification. The editable master is maintained in the [canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-242-the-incompatibility-of-quantum-and-gravitational-readability.md).

R²D canon by Josh E. Baker and Julie A. Ellsworth. Manuscript and formalization by Josh E. Baker. [Rights notice](LICENSE).
