# R²D Addendum 247 — Arithmetic Reciprocity and the Compatibility of Addition and Multiplication

Josh E. Baker · December 29, 2026 · Author-approved canon publication

[Canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-247-arithmetic-reciprocity-and-the-compatibility-of-addition-and-multiplication.md) · [PDF](R2D-Addendum-247-Arithmetic-Reciprocity.pdf) · [Manuscript snapshot](text/addendum-247-arithmetic-reciprocity-and-the-compatibility-of-addition-and-multiplication.md) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Named declarations and dependencies](verification/theorems.csv)

The paper begins with the two parities of the one-motor and two-motor selection counts. The main theorem specifies when a completely multiplicative reading can be recovered from a fixed finite collection of such comparisons. Sections 247.6–247.7 give a rule that passes every finite prime test if the character can change from one sample to the next. Section 247.8 constructs the associated cyclotomic character when a common finite record exists.

## Scope of the formalization

The package contains 147 explicitly named theorems for Addendum 247. The dependency-free Lean project has 119 and the Mathlib extension has 28. The core project includes two source modules from Addenda 245 and 246 so that the proof uses the original definitions and theorems. Counts exclude these earlier results and Lean-generated auxiliary declarations.

The Mathlib supplement uses actual complex Dirichlet characters, roots of unity and field automorphisms. The classical identification of a power automorphism with arithmetic Frobenius and the Kronecker–Weber theorem are referenced in the paper. The package makes no claim to verify the full Langlands program.

## Reproduce the checks

Use Python 3.10 or later and Lean 4.19.0 with Lake. From the extracted Addendum247 folder, the following command builds the core in a new temporary directory, verifies the packaged checksums, audits theorem dependencies and reruns the numerical examples. It needs no external Lean libraries.

~~~sh
python3 -B verify.py
~~~

For the **complete verification**, use a Mathlib 4.19.0 checkout at commit c44e0c8ee63ca166450922a373c7409c5d26b00b with its compiled dependency cache. If you already have that checkout, use only the last command with its actual directory.

~~~sh
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get Mathlib/NumberTheory/PrimesCongruentOne.lean Mathlib/NumberTheory/LegendreSymbol/JacobiSymbol.lean Mathlib/NumberTheory/DirichletCharacter/Basic.lean Mathlib/NumberTheory/Cyclotomic/Gal.lean Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean Mathlib/Data/Complex/Basic.lean)
python3 -B verify.py --mathlib-dir ../mathlib4
~~~

The complete check rebuilds the core, compiles all five additional source modules with warnings as errors and audits both sets. The first two commands fetch Mathlib and its dependencies. The verifier itself needs no network access. A directory supplied to the verifier must contain Mathlib and its cached dependencies under .lake. The optional --record flag writes fresh logs to a directory outside the package.

[Core build](verification/core-build.txt) · [Core audit](verification/core-axioms.txt) · [Mathlib build](verification/mathlib-build.txt) · [Mathlib audit](verification/mathlib-axioms.txt) · [Numerical output](verification/examples.txt) · [SHA-256 manifest](SHA256SUMS)

The standalone sources also include Lake configuration in both projects. The verification record was produced using the clean-copy Python workflow above. No compiled Lean objects or third-party libraries are redistributed.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).

## Print source

The print layout with the mathematical plot is included in [print/Addendum247.typ](print/Addendum247.typ). It was rendered with Typst 0.15.2 using Libertinus Serif and IBM Plex Sans. Both editions include the plot of equation 247.1 at the integer counts.
