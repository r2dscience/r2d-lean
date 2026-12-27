# R²D Addendum 217 — What Must Different Intelligences Agree Upon?

*What each of us can tell and what we can tell together*  
Josh E. Baker · December 27, 2026 · Author-approved for canon publication

[Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-217-what-must-different-intelligences-agree-upon.md) · [Text at verification](text/addendum-217-what-must-different-intelligences-agree-upon.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Verification run](verification/run.txt) · [Finite counts](verification/tables.csv)

Two people can have no variable answer that each can give alone, yet be able to answer every question about the assignment together. If each sees a hundred classes and the common classification is trivial, the possible joint counts run from 199 to 10,000. Every integer in that interval occurs. The result concerns the complete table of admitted pairs, with one entry per distinct pair.

A different question concerns learning the correspondence itself. Two calibrated dials can have 100 common and joint classes. Translating them requires one measurement for a hidden displacement, or 99 in the worst case if arbitrary wiring is possible.

## Check the project

Use Lean 4.19.0 with Lake and Python 3.10 or later. The Lean development uses only the standard distribution. It has no external Lake dependencies. With these tools on the path, run the following command from this directory.

~~~sh
python3 verify.py
~~~

The verifier checks the recorded file hashes, builds the eight modules afresh in a temporary directory with warnings treated as errors, checks the dependencies of compiled theorem declarations including compiler-generated declarations with [Audit.lean](Audit.lean), asks Lean for the dependencies of every named theorem including private helpers, and repeats the independent finite checks. It compares the resulting index, dependencies and table counts to the archive. The console log can differ in build order.

For the Lean build alone, run `lake build`. For the finite checks alone, run `python3 scripts/check_counts.py`. Use `python3 verify.py --record` only when preparing a new verification record after an intentional edit. It replaces the records and checksums in that working copy.

## Read the results

The eight modules contain 64 public theorem declarations and 39 private helpers. The index gives a source line for each. The permitted dependencies are Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. The proof guide identifies the principal results, how they connect and what is outside their scope.

The manuscript includes a proposed study of collaboration in §217.10. No new participant sessions were conducted. The finite counts are mathematical examples. The article in §217.9 refers to the existing Addendum 216 experiment.

## Typesetting

The Markdown source is primary. Its page comments are invisible in a normal Markdown rendering. An optional print script uses Pandoc 3, XeLaTeX with the standard LaTeX packages, and the fonts Liberation Serif and Noto Sans. Run `python3 scripts/layout.py` to produce a nine-page standalone edition under `print/`. The verification uses neither these fonts nor the typesetting tools.

## References

- Josh E. Baker, [Addendum 139, §§8–10](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-139-observational-coherence-across-recursive-backgrounds.md), on common readings and the common domain.
- Josh E. Baker, [Addendum 178, §1](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-178-information-and-recursive-replacement.md), on pressure, volume and signed work.
- Josh E. Baker, [Addendum 191, §6](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-191-information-does-not-push.md), on attention.
- Josh E. Baker, [Addendum 214](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md) and [Addendum 216](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-216-who-is-taking-the-turing-test.md), on joint constraints and experimental intelligence.
- A. Vaswani et al. (2017), [Attention Is All You Need](https://proceedings.neurips.cc/paper_files/paper/2017/file/3f5ee243547dee91fbd053c1c4a845aa-Paper.pdf), §3.2.1, for the operation used in §217.8.
- M. Vaccaro, A. Almaatouq and T. Malone (2024), [When combinations of humans and AI are useful](https://doi.org/10.1038/s41562-024-02024-1), *Nature Human Behaviour* 8, 2293–2303, for the empirical comparison in §217.10.

Manuscript and software © 2026 Josh E. Baker. R²D canon by Josh E. Baker and Julie A. Ellsworth. All rights reserved.
