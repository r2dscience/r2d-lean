# R²D Addendum 212 — Mercury Between Perihelia

*What the outward crossing retains after the orbit is fitted*  
Josh E. Baker · December 26, 2026 · Author-approved for canon publication

[Canon manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-212-mercury-between-perihelia.md) · [Text at verification](text/addendum-212-mercury-between-perihelia.md) · [Proof index](PROOFS.md) · [Numerical companion](numerics/README.md)

## What survives the return?

At fixed turning radii, the profiles of [Addendum 210](../Addendum210/README.md) give the same angular advance. The time occupied per unit angle is greater on the far side of the comparison. Consequently, a positive change of profile delays the outward crossing while shortening the full radial period. [Mercury.lean](R2D212/Mercury.lean) proves these inequalities and recovers the parameter from the interval between crossings and the period. It also compares the shifts at a common time and a common radius.

The radio measurement adds the Earth, the signal paths and the adjustment of the orbit. [Fit.lean](R2D212/Fit.lean) derives which part of a profile change remains after least-squares fitting. [Passages.lean](R2D212/Passages.lean) counts the labels that match or improve on the chosen reference on every passage and the labels that meet the pooled criterion.

For the labels −1, 0 and +1, both criteria retain one. Add +0.02 and the separate passages retain one, while the pooled reading retains two. [Rounding.lean](R2D212/Rounding.lean) proves these counts from bounds on the printed scores. Those bounds quantify rounding. The independent [numerical comparison](numerics/results/passages212.csv) describes a retrospective adjustment of reduced MESSENGER data. Smaller physical departures from reciprocity remain unresolved.

## Verify the mathematics

Use Lean 4.19.0, Lake, Git and Python 3.10 or later. The [manifest](lake-manifest.json) pins mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its dependencies. In this directory, run the following in a POSIX shell.

~~~sh
lake exe cache get $(cat imports.txt)
python3 verify.py
~~~

For a full mathlib cache use `lake exe cache get`. The verification script checks pinned revisions, builds the 12 modules with warnings treated as errors, compiles [39 regression examples](Tests.lean), audits the [130 theorem declarations](Audit.lean) and compares the report with the [recorded audit](verification/axioms.txt). [checks.py](checks.py) uses only the Python standard library. It tests 7,776 signed integer replacements, recomputes the 28-row scores and both counts, and checks all 17 empirical table rows. The [verification record](verification/run.txt) lists the results.

The original verification used local source archives at the nine pinned revisions, supplied through Lake’s package overrides. The script also supports this route with `--packages` pointing to a Lake path manifest and `--archives` to the corresponding directory of GitHub source archives named by package with the .tgz extension. It checks the embedded commit IDs and compares the Lean sources and configuration files. Ordinary checkouts use Git. Passing `--record` regenerates the two verification reports.

To check the distributed files before a rebuild use `sha256sum -c SHA256SUMS`. To repeat just the Lean commands use the following.

~~~sh
lake --wfail build R2D212
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
~~~

## Reproduce the observational comparison

The [numerical instructions](numerics/README.md) cover the separate Python environment, JPL sources, DE421 primary fit, optional DE440 sensitivity check, the clock quadrature and the two score criteria. Re-estimating the orbit is separate from running the Lean proofs. The physical identification of completion fractions, the spherical model and the tracking inputs remain premises of the application.

See [LICENSE](LICENSE) for the rights notice.
