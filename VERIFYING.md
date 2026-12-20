# Reproducing version 0.1.0

## What is checked

Both projects pin Lean 4.19.0. Part I pins Mathlib v4.19.0 at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Addendum 181 uses only Lean’s standard library. Each directory has its own Lake manifest, root module, tests and audit. Keep the two directories separate.

From the repository root, run `python3 verify.py --get-cache`. After initial setup, run `python3 verify.py`. For an existing, matching local Lake package override, use `python3 verify.py --packages /path/to/override.json`. This last option applies only to Part I. Use Python with assertions enabled.

1. The driver builds each project with warnings treated as errors and checks its examples.
2. [Part I’s audit](PartI/Audit.lean) traverses the theorems in all imported project modules, including internal helpers. It rejects project logical axioms and proof dependencies outside propositional extensionality, quotient soundness and classical choice.
3. [The Addendum 181 audit](Addendum181/Audit.lean) requests the dependencies of its 28 named theorems. The driver compares each project’s report against the [Part I](PartI/audit.txt) and [Addendum 181](Addendum181/audit.txt) reference outputs, allowing reordering.
4. The driver checks the inventory of named declarations and examples and runs the five Python scripts below. A failure returns a nonzero exit code.

| Check | Purpose |
|---|---|
| [verify_171.py](PartI/verify_171.py) | Fixed-origin passage counts |
| [verify_172.py](PartI/verify_172.py) | Fixed-order counts |
| [verify_carry.py](PartI/verify_carry.py) | Carried words and passage divisions |
| [verify_occupancy.py](PartI/verify_occupancy.py) | Profiles and weighted tests |
| [verify_six.py](PartI/verify_six.py) | Numerical controls, exchanges, recurrence pairs and joint parameters |

These finite enumerations supplement the formal proofs. A theorem count measures named declarations, including supporting lemmas. The names and source locations are in [Index.md](Index.md).

## Reproducibility record

[Verification.txt](Verification.txt) records the local checks. The authoring environment used cached dependencies and a local Lake override. The online dependency bootstrap and a GitHub-hosted run are separate checks. The [verification workflow](.github/workflows/verify.yml) is available on manual dispatch. It has read-only repository permissions. Publishing the repository does not start a hosted proof computation.

On Linux, compare file contents with the two bundled manifests from the repository root.

```sh
sha256sum --check SHA256SUMS
(cd PartI && sha256sum --check SHA256SUMS)
```

Each manifest covers its own tree except itself. The top-level manifest also covers the Part I manifest. The distribution uses UTF-8 and LF line endings. Checksums detect changes relative to the included lists. They do not authenticate the author.

## Limits

The mathematical interpretation depends on the exact types and hypotheses. In particular, the tests for all 64 combinations of five numerical laws and terminal openness use a weaker count model. They do not establish independence from all definitions of the canon. The physical source of terminal direction remains open.
