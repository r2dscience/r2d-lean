# Mathematics Before Occupancy

**R²D Addenda 233–235** · Josh E. Baker · December 28, 2026  
Author-approved for canon publication

[Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Axiom audit](verification/axioms.txt) · [Verification record](verification/clean-run.txt)

## One argument across three addenda

| Addendum | Canon | Text at verification | Lean modules |
|:---|:---|:---|:---|
| 233 · Mathematics Before Occupancy | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-233-mathematics-before-occupancy.md) | [Copy](text/addendum-233-mathematics-before-occupancy.md) | [Priority](lean/Priority.lean) · [Replacement](lean/Replacement.lean) |
| 234 · Physical Realization Is Constrained by Mathematical Compatibility | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-234-physical-realization-is-constrained-by-mathematical-compatibility.md) | [Copy](text/addendum-234-physical-realization-is-constrained-by-mathematical-compatibility.md) | [Realization](lean/Realization.lean) |
| 235 · Prime Recurrence and the Elementary Multiplicity of Replacement | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-235-prime-recurrence-and-the-elementary-multiplicity-of-replacement.md) | [Copy](text/addendum-235-prime-recurrence-and-the-elementary-multiplicity-of-replacement.md) | [Joining](lean/Joining.lean) · [PrimeWeight](lean/PrimeWeight.lean) · [AllFolds](lean/AllFolds.lean) · [Recurrence](lean/Recurrence.lean) · [Minimum](lean/Minimum.lean) |

**233**  An enclosing comparison determines which alternatives count together before any one of them is occupied. Two enclosures can admit the same occupied history and every adjacent total while assigning opposite signs to a multiplicity difference. A three-place comparison recovers the distinction.

**234**  Any sufficient physical state must distinguish two preparations if the same subsequent test requires different responses. In the three-place model the minimum is one, three, four or twelve states, according to which endings the enclosure must recognize.

**235**  The displacement of hidden changes identifies the compatible extensions of a joint recurrence. At a prime power the smallest nonconstant classification stable under common addition and rotation has $p$ classes. Requiring completion through $r$ successive differences needs exactly $p^r$ states when every hidden ending is permitted.

[Synthesis](lean/Synthesis.lean) joins the three arguments. The shared module proves that an undersized record must merge two beginnings that a permitted ending distinguishes. This is a mathematical constraint on a proposed realization. The physical comparison must be identified by experiment.

## Verification

The nine modules contain 250 named theorems. [Theorem data](verification/theorems.csv) · [Verification script](verify.py) · [Checksums](SHA256SUMS)

## Reproduce the formal check

Use Lean 4.19.0 with Lake, and Python 3.10 or later for the wrapper. Only Lean's bundled libraries are imported. To check an unchanged checkout, run the following command from this project directory.

    python verify.py

This checks the hash manifest, copies the source to a new temporary directory without build products, builds with warnings fatal, audits all theorems in the nine modules and compares the 250 named source declarations against the saved inventory. To run just the Lean portion, use the following commands.

    cd lean
    lake --wfail build
    lake env lean -DwarningAsError=true Audit.lean

The audit includes generated declarations. The source count includes lemmas and supporting identities. Neither number measures independent scientific findings. The allowed foundation is Lean's standard propositional extensionality, classical choice and quotient soundness. There are no project axioms or admitted proofs.

## Reproduce the other checks

The optional command also runs the finite computations and the two spectral comparisons.

    python verify.py --numerical

The Python calculations were run with NumPy 2.3.5 and SymPy 1.14.0. The supplied ordinates come from the Evaluation 006 calculations. To recalculate them for the original five comparisons, install mpmath and run `python numerical/spectral_006.py --fresh`. Exact computations are separate from the numerical approximations. Finite zeta sums have no certified tail bound here.

- `PROOFS.md` maps the numbered text to its formal statements and lists the assumptions.
- `verification/theorems.csv` gives the source file, line, qualified declaration and audited foundational dependencies.
- `verification/axioms.txt` covers named and generated theorems. The other logs record clean compilation, exact calculations and spectral checks.
- `SHA256SUMS` covers the delivered content except itself. Running `python verify.py --skip-hashes` allows intentional text edits while retaining the formal checks.

## Scope and credit

The canonical text is maintained in [R²D Canon and Addenda](https://github.com/r2dscience/r2d-canon-publication) by Josh E. Baker and Julie A. Ellsworth. The text directory preserves a copy of the manuscripts and figures at verification. The numerical checks are separate from the formal theorems. The proofs establish consequences of the specified comparisons and do not determine which physical systems realize them.

Software and formalizations © 2026 Josh E. Baker. All rights reserved.
