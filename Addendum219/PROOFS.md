# Addendum 219 · Correspondence between the manuscript and Lean

The source namespace is `R2D219`. The links below open the modules. The [source index](verification/theorems.csv) gives each theorem's source line, visibility, qualified name and axiom dependencies.

## 1. The enclosing catalogue

[Profiles](R2D219/Profiles.lean) represents the finite domain by a list `xs`. A list of distinct entries represents a finite set. The proof also accommodates repeated entries in an occurrence record. The two functions $\rho$ and $\pi$ classify the same entries by part and by readable label.

- `part_pos` expresses nonempty joint membership by a witness in the original catalogue.
- `catalogue_active` uses coverage by the label list and surjectivity onto the parts to prove that every part has a positive count.
- `catalogue_identity` proves (219.1). The direct count of a label in the catalogue equals the sum over an exhaustive list of distinct part names. Surjectivity is needed for active rows, while this identity allows empty rows.

In the application each label is entered once in the comparison list. The agreement lemmas also allow repetition, which weights the repeated label. A repeated contribution profile occupies its own list position throughout.

## 2. General bound

| Manuscript | Module and declarations | Content of the checked result |
|---|---|---|
| (219.2)–(219.4) | [Profiles](R2D219/Profiles.lean) · `agree_whole`, `total_agreement`, `within_le`, `agrees_zero`, `no_gain_iff` | Bilinearity against the total profile, $T=\sum_i B_i$, $Q_i\le B_i$, and the characterization of disjoint supports |
| Lemma 219.1, lower bound | [Bound](R2D219/Bound.lean) · `within_le_square`, `within_eq_square_iff` | $B_iQ_i\le B_i^2$ with equality at $Q_i=B_i$ for positive $B_i$ |
| Lemma 219.1, upper bound | [Schwarz](R2D219/Schwarz.lean) · `paired_squares`, `projection_upper`, `projection_upper_eq_iff` | $B_i^2\le Q_iT$ with equality exactly when all two-coordinate cross products agree |
| Theorem 219.1, abstract count | [Bound](R2D219/Bound.lean) · `count_bound`, `count_bound_eq_iff`, `count_bound_strict` | Bound for a list of positive records satisfying $Q_i\le B_i$, strict away from the equality case |
| Theorem 219.1, profiles | [Simultaneous](R2D219/Simultaneous.lean) · `total_positive`, `simultaneous_bound`, `extremal_iff`, `equal_projections_iff`, `three_parts` | Application to the actual profile counts, including the converse and the three-part specialization |
| Corollary 219.1.1 | [Attainment](R2D219/Attainment.lean) · `sharp_for_every_size` | Construction with one distinct label in each of $n$ nonempty parts for every $n>0$ |

For nonempty active profiles, $Q_i$ and $T$ are positive. Thus $nB_i^2\ge TQ_i$ means $r_i\ge 1/n$. The conjunction of all reversed weak inequalities expresses attainment of the upper bound on the smallest angle. Lean checks the count comparison, using two successive elementary square inequalities for (219.6). The manuscript gives the sum-of-squares expression and uses monotonicity of $\cos^2$ on the first quadrant to introduce angles.

## 3. Cyclic comparison

[Cyclic](R2D219/Cyclic.lean) specializes to the three count coordinates. The three cyclic shifts are positions of a single specified comparison. Its inputs are natural numbers.

- `whole_profile`, `part_whole_agreement`, `whole_agreement` and `total_square` give $s=(K,K,K)$, $B_i=K^2$, $T=3K^2$ and $K^2=Q+2C$.
- `part_fraction` and `axial_factor` give Theorem 219.2 with denominators cleared. In particular, $3B^2=QT+2CT$. Division by $2QT$ for $K>0$ yields $(3r-1)/2=C/Q$.
- `next_agreement`, `previous_agreement` and `rotate_preserves` supply the pair comparison of Corollary 219.2.1. `agreement_gap`, `cross_zero_iff`, `axial_zero_iff` and `cross_eq_self_iff` determine the two endpoints. The second angular derivation with a $120^\circ$ rotation is given in the manuscript.
- `separated`, `intermediate` and `identical` verify the three witnesses of Corollary 219.2.2. `signed_cancellation` checks the signed counterexample in §219.6.

## 4. Physical applications

[Contrast](R2D219/Contrast.lean) writes $p_i=k_i/K$ and uses $K-3k_i$ for $K D_i$. Theorems `sum_zero`, `squared_sum`, `squared_sum_zero_iff` and `all_zero_iff` check the integral identities of Proposition 219.3. `third_axis_zero_iff` and `same_axis_different_squares` isolate the loss of one transverse distinction. `six_peers` checks the binary example from Addendum 106. The real-valued expansion and the dipolar response law appear in the text.

[Tides](R2D219/Tides.lean) uses common integer units. For $\beta=b/d$ and an outward ratio $j/L$, the positive normalization factors have been omitted. The functions `inward` and `combined` retain the signed rates after multiplication by $d$ and $dL$, respectively.

| Result | Lean declarations | Cleared relation |
|---|---|---|
| (219.18) | `common_scale_iff` | A common positive factor preserves the tested fraction |
| Proposition 219.4, inward | `inward_identity`, `inward_zero_iff` | $dF=b(F+M)$ |
| Proposition 219.4, matched | `matched_identity`, `matched_zero_iff`, `two_thirds_zero_iff` | Given $N+Q'=F+M$, balance requires $LF=j(F+M)$. At $j/L=2/3$, this is $F=2M$ |
| (219.20) | `angular_identity`, `monthly_zero_iff`, `magic_fortnightly_positive` | Writing $\sin^2\varepsilon=u/v$, the monthly zero requires $3u=2v$ for positive response. The fortnightly term remains positive |
| (219.21) | `magic_inward_positive`, `magic_matched_positive` | Both scaled signs are positive under their respective hypotheses |

The manuscript uses the physical calibration of the cited models. Lean proves conditional integer identities and inequalities. It does not infer the response coefficients, an actual orbital trajectory or the renewal of an enclosing gravitational occurrence.

## 5. Independent calculations

[checks.py](checks.py) tests all 17,576 triples of nonzero three-coordinate profiles with entries from 0 to 2. It finds 12 extremal triples. This finite check complements the general proof for arbitrary finite sizes. The script enumerates the 91 cyclic rows with total 12, checks the directional contrasts with rational arithmetic and substitutes the first crossings from (219.23) back into the two scaled powers. The stored obliquities are in degrees. Power columns use common relative units. The rate columns divide the eccentricity rate by $K_e q$.

The helper scripts and audit are supplied for reproducibility. The Lean kernel checks the proof terms during a fresh build.

