# R²D Formal Foundations — Addendum 191

**Information Does Not Push** · Josh E. Baker · December 23, 2026.

This standalone Lean 4.19.0 development documents the mathematical reconstruction and finite compatibility results in the author-approved addendum. No Mathlib dependency is required; it uses only Lean's Std library. This is the standalone published proof companion to the author-approved text.

## Run locally without network

With Lean 4.19.0 already installed:
```sh
LEAN_BIN=/absolute/path/to/lean ./verify.sh
```
Or put Lean on PATH and use `./verify.sh`. The script compiles the source directly, adds and executes `#print axioms` commands for every named theorem on a fresh temporary copy, then runs the independent Python finite checks. A conventional Lake project file and toolchain pin are included for users whose local toolchain is already installed. The direct Lean compilation, not a network-dependent Lake build, is the verified path.

## Evidence
- `R2D191.lean`: 33 named theorems, all successfully checked locally.
- `Verification.txt`: full local compiler/axiom audit and Python check receipt.
- `checks.py`: enumerates every binary word and proper assignment for dimensions 1–8; independently verifies phase counts, proper count profiles, opposite completions and both cube-edge classifications.
- `Index.md`: theorem-to-addendum crosswalk.
- `text/`: source snapshot of the approved addendum.
- `SHA256SUMS`: source/receipt manifest.

The audit lists only subsets of `propext`, `Quot.sound`, `Classical.choice`; four theorems use no axioms. No sorryAx, custom project axioms, external CAS or native-decide oracle is used. The finite count proof is general, not an enumeration restricted to eight switches.

## Scope
The parity classifications and exact counts are formal mathematical results. The transcript lemma establishes equality of product counts for lists of proper episode patterns; the addendum separately justifies how permitted adaptive transcripts correspond to such patterns (deterministic policies conditional on their independent random seed, fewer than all coordinates per episode, independent uniform fresh arrangements). The generic reconstruction and repeat-update theorems do not claim that all computational representations lose all enclosing distinctions. Experimental introspection, physical entropic causality and experience are not derived as universal empirical theorems.
