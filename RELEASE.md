# R²D Formal Foundations v0.1.0

This first public edition brings together two Lean projects by Josh E. Baker. They accompany the R²D canon by Josh E. Baker and Julie A. Ellsworth.

## Results

- A five-place example shows how the same enclosing identity admits two occupied profiles. The permitted replacements determine whether the profiles can be distinguished.
- In finite models the first five realization laws follow under explicit conditions. A single comparison of marked exchanges yields both the efficiency law and the background law when every reverse choice is covered and the background has the minimum size required to distinguish choices.
- A two-level construction realizes the five equations with an open terminal path. The terminal order is supplied. The physical origin of causal direction remains a premise.
- In the two-switch experiment, changing the allowed instructions raises the minimum number of predictive states from two to four.

## Contents

The release contains 906 named theorems, including supporting lemmas, and 98 Lean examples. The five Python enumerations are separate checks. The two Lean projects use Lean 4.19.0. Only Part I requires Mathlib, pinned to v4.19.0.

Begin with [The six realization postulates](PartI/R2D-Six-Postulates.pdf) and the [proof map](PartI/SixPostulates.md). Run `python3 verify.py --get-cache` from the extracted repository root. See the [verification guide](VERIFYING.md) for details.

The source and reports are publicly readable. All rights reserved. See [LICENSE](LICENSE).
