# R²D Addendum 212 — Mercury Between Perihelia

## Numerical companion to Addendum 212 · December 26, 2026

The analysis uses reduced MESSENGER observations to compare members of the family in [Addendum 210, §§210.16–22](https://github.com/r2dscience/r2d-canon-publication/blob/ec83dd794d017c1a85432ca42ceb69e3a9435004/addenda/addendum-210-what-closes-at-perihelion.md). The profile fits, score comparisons and numerical checks are calculations for this addendum. JPL supplies the underlying measurements, station data and reference ephemerides. The calculations are separate from the Lean verification of Addendum 210.

## Reproduce

In a fresh directory with Python 3.12, run the following. Allow a few tens of seconds. The primary ephemeris DE421 and the Earth orientation file come with skyfield-data. No network access is required after installing the dependencies for the primary run. To verify the archive before rerunning, run `sha256sum -c SHA256SUMS` from the parent Addendum212 directory. A run overwrites the corresponding CSVs in results.

~~~sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1
python3 run.py
python3 checks.py
python3 addendum212.py
~~~

The secondary run uses [JPL DE440s](https://naif.jpl.nasa.gov/pub/naif/generic_kernels/spk/planets/de440s.bsp). Download that kernel to the project directory and run **python3 run.py de440s.bsp** to reproduce both sets of CSVs. Check input hashes in run.log. DE440 used MESSENGER. Only DE421 predates the arc. Both runs use the same reduced observations. Supplied example outputs are run.log and checks.log. Paths to local data files are resolved from the scripts. The optional kernel argument must point to DE440s. Small floating-point differences are expected.

## Checking the new comparisons

For a quick independent check of the timing formulas and the archived score tables, run **python3 addendum212.py** with only mpmath installed. The program reads both archived prediction files. It produces **results/passages212.csv** with seven groups and one pooled comparison for each model and ephemeris. The primary manuscript table uses DE421 and mer. The horizontal segments on the last page use lo and hi. They are deterministic score comparisons. They carry no assigned confidence level.

The summary columns are n (row count), zero, plus and minus (RMS errors at the three stated profiles), G (the unit response after refitting), b (minimum of the squared error on the line), lo and hi (endpoints for a score no worse than zero, truncated to the profile domain), trial_002 (RMS at +0.02) and zero_wins (number of individual rows on which zero is closest). Units for RMS and G are metres. Group boundaries are gaps of over ten days in the selected records. Group results use one common adjustment per profile. Neither the group minima nor the pooled minimum was used to set the benchmark profiles.

The primary rerun recomputes DE421 and leaves the archived DE440 files in place. The additional kernel is necessary to refit DE440. The numerical log for the new results is **addendum212.log**.

The optional figures can be generated with **python3 figures212.py** after the table check. It also requires ReportLab 4.4.10 and DejaVu Sans Regular and Bold. Set the font folder near the top of that script to the local font directory if necessary. The first figure compares the same radial mark with the same reference epoch at each mark, using the fixed-turn spherical orbit. The second shows which profiles equal or improve on the reciprocal score.

## Analytic check of §212.5

Use $L_*,d$ from (212.7). Let $s=\sqrt{1-e^2}$ and $k=(1-2x)(1-4x)$. Partial fractions give

$$
\frac{2xP(q)w(q)}{L_*d}
=1-\frac{4x}{1+q}-\frac{k}{1-2x-2xq}.
$$

For $a>|b|$, substitute $z=\tan(\chi/2)$ to integrate $1/(a+b\cos\chi)$. Over the first quarter the result is $\arccos(b/a)/\sqrt{a^2-b^2}$. Over the full cycle it is $2\pi/\sqrt{a^2-b^2}$. Thus

$$
A=\frac{L_*}{2}\left[d\left(\frac{\pi}{2}-\frac{4x}{s}\arccos e\right)
-k\arccos\left(\frac{-2xe}{1-2x}\right)\right],
\qquad
B=\pi L_*\left[d\left(1-\frac{4x}{s}\right)-k\right].
$$

Cancellation in these expressions requires extra digits. The check uses 50 decimal digits, evaluates both integrals separately by quadrature and tests absolute agreement within $10^{-40}$ seconds for the given nominal inputs. This checks numerical consistency. Observational precision is a separate matter.

## Observational inputs

- [JPL Solar System Dynamics, MESSENGER reduced data and format](https://ssd.jpl.nasa.gov/dat/planets/messenger.txt). The numerical rows are in messenger.txt in source order. **R. S. Park et al. (2017), Astronomical Journal 153, 121**, [doi:10.3847/1538-3881/aa5be2](https://doi.org/10.3847/1538-3881/aa5be2). JPL used Doppler-based spacecraft orbits to reduce the observations to Mercury's center. Terrestrial atmosphere, plasma and equipment corrections have been applied. Delay and station errors remain. Within a pass, errors can be correlated.
- [JPL DSN coordinates](https://ssd.jpl.nasa.gov/dat/planets/stations_19jul2013.txt). stations.txt preserves station identifier, three coordinates and three velocities for the 13 stations. All transmitters equal their corresponding receivers. DSS 24, 25 and 26 need the final column subtracted in microseconds from the reception tag. The light time is unchanged.
- [Folkner, Williams & Boggs 2009, DE421](https://ipnpr.jpl.nasa.gov/progress_report/42-178/178C.html), [Park et al. 2021, DE440/441](https://ssd.jpl.nasa.gov/doc/Park.2021.AJ.DE440.pdf), [IERS Conventions 2010](https://iers-conventions.obspm.fr/), [station transformation, Eq. 4](https://arxiv.org/html/1203.4408v1), [JPL nominal elements](https://ssd.jpl.nasa.gov/planets/approx_pos.html). The nominal elements label the radial window. All baseline positions and velocities come from numerical ephemerides.
- Raw JPL source table SHA256 as retrieved was d507c00d8f0dec247b9fbe8019674ebefd41671ebec895c48ce7f33d85a3cc12. The distributed file contains the 813 numbers-only rows with month and time tags, omitting the header and normalizing whitespace. To check a new copy, use numpy.loadtxt with dtype=str for both tables and compare field by field. No SPK binaries are redistributed.

## Reading the outputs

For each ephemeris, predictions.csv (with the corresponding prefix) contains one row per observation. Fields ending in _m are in metres of one-way equivalent range. Positive residual means observed delay exceeds modeled delay. UTC_tag is the original station reception tag before the cable correction. The model uses the corrected time. phase_deg is a nominal signed radial phase from the Sun-relative ephemeris state at the reflection time. Positive is outward. test=1 selects 80° to 100° on the outward branch. The outward.csv files are the corresponding 28 rows. In the data, the 28 rows span seven passages. Inward is near −90°.

For each fixed parameter, the training set determines its own nuisance fit. With training matrix X, residual vector r and unit template s, solve X B ≈ [r, s] by column-normalized SVD. At every validation point the error is (r − X B₁) − λ(s − X B₂). This is algebraically equivalent to refitting r − λs for each λ. checks.py verifies this via three separate QR fits. There is no assumption of 813 independent Gaussian errors. The test is retrospective. In particular the full table was available during model development.

- **mer** changes Mercury’s dynamics and holds the radio and Earth laws at baseline. This isolates the signal from the orbital calculation. **joint** applies the same profile with fixed nominal p to Mercury, the Earth–Moon barycenter and the two radio paths. It is a conditional extension. The Earth–Moon relative ephemeris is kept fixed. Only the leading perturbations from the spherical solar field are varied.
- **primary** adjusts 13 constant range offsets, six Mercury state coordinates and three Earth–Moon barycenter (EMB) state components. At the arc midpoint the EMB radius and its radial and tangential velocities vary, with the reference orientation fixed. **all_states** frees the other three EMB components. **solar** adds the dynamical responses to solar GM and J₂. **all_solar** also frees all EMB components. **separate** adds two independent columns for the EMB and ray responses to the solar fit, with the Mercury response tested alone. **flexible** adds delay and plasma shapes, independent secular rotation terms and 88-day offsets to solar. **all_flexible** also frees the reference orientation. **offset_only** replaces the 13 offsets in primary with a single constant. These are diagnostics. Unconstrained nuisance values can be physically excessive, especially in unit-parameter trials.
- sensitivity.csv gives training-set and validation statistics by configuration and angular window. n is the validation count. r0, r1 and rneg are held-out RMS for λ = 0, +1 and −1. gain is the RMS change for unit λ after training-set nuisance adjustment. b_train is the unconstrained linear estimate from the training rows. rfree scores that estimate on the validation rows. b_test is the coefficient minimizing the validation error along the fixed, training-adjusted line, included only as a diagnostic. Each fit uses equal weights. No formal uncertainty follows from these comparisons.
- guards.csv keeps the original 28 for scoring and omits progressively larger windows from fitting. This tests whether immediate neighbors drive the comparison. checks.py verifies the isolated orbit against a closed-form solution, compares the ray integral with integration by parts, and repeats the predictions via independent least squares. run.py checks numerical step size, quadrature and linear injection.

## Scope

The observable is a two-leg light-time closure, scaled by c/2. The baseline includes approximate relativistic delays, Earth orientation and tides. The alternative is a first-order variation around those ephemerides. The variational equations include solar and planetary Newtonian gradients and mutual Mercury–EMB coupling, with other planet trajectories fixed. The radio model varies the radial spatial metric at fixed areal coordinates, including the corresponding motion of both ends in the shared case. The optional plasma column represents the line integral through a 1/R² electron density up to a constant. The nominal elements and p are fixed during the linearization. The additive common-clock offset cancels in the elapsed signal time. This is a restricted model. It does not reprocess raw spacecraft Doppler, model the full three-body tracking correction anew, or jointly solve a planetary ephemeris. The fitted nuisance terms, approximate station motion, unmodeled signal delays, data reduction and correlated errors matter for small departures.
