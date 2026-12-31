# What the proofs establish

The addendum illustrates established statements from the [R²D canon](https://github.com/r2dscience/r2d-canon-publication/tree/5378ccb7fe43781ab7bfb312abb0dbe24614d507). The Lean files calculate the examples. They introduce no new physical postulate. [The theorem index](THEOREMS.md) links every named result to its declaration.

## 1. What counts as One? (§§261.1–261.2)

[Counting.lean](R2D/Counting.lean) implements the fiber count from Part I, Appendix A, Definitions 7 and 8. For a list enumerating each realization once, `W xs π i` counts the entries classified as $i$. The proof of enumeration independence uses permutation of the lists. An injective renaming of the class labels preserves the same count for the corresponding class.

[Figure.lean](R2D/Figure.lean) applies this rule to the three immediate assignments. Local indices start at zero. In a pair or triple the earlier indices locate the enclosing identity.

| Domain | Classification | Size of one fiber |
|---|---|---:|
| Red addresses $r$ | Send every red to the blue circle | 5 |
| Green addresses $(r,g)$ | Retain $r$ | 3 |
| Dot addresses $((r,g),j)$ | Retain $(r,g)$ | 6 |
| Dot addresses $((r,g),j)$ | Retain $r$ | 18 |

The three immediate fibers use different domains. The formal calculation distinguishes them from the composite fiber in the last row. The lists enumerate every red, green and dot address exactly once. In particular the full dot list has length 90. For an extension by the same local list at each address, the earlier fiber size is multiplied by that list’s length. This is the common conversion in Addendum 172 §172.7. The calculation does not assume independent state choices among different physical systems.

The finite model takes its arities from the figure. [figure.py](checks/figure.py) separately recovers parenthood from the geometry of the actual SVG. It checks strict containment including strokes, disjoint siblings, unique parents and all 90 triples using rational coordinates. It also checks the original file hashes. The figure checks run outside Lean.

## 2. What fails to follow from a count? (§261.3)

[Grouping.lean](R2D/Grouping.lean) gives the marked dots fixed names. A and B occupy slots 0 and 1 of the first green circle in red 0. C occupies slot 0 of the next green circle. Exchange A and C. The exchange is its own inverse. It permutes the complete list, preserves every red assignment and all fifteen green fiber sizes, and separates A from B. The final theorem rules out even a rule given all fifteen sizes and the two names, if the rule must work for every assignment respecting the red circles. This is the issue raised by Addendum 260 §§260.2–260.5.

## 3. Which two states? (§261.4)

[Muscle.lean](R2D/Muscle.lean) distinguishes the two conditions of the selected experiment from the two fitted probe orientations. Its data are the reported central percentages in [Baker et al. (1998), Fig. 5](https://doi.org/10.1073/pnas.95.6.2944). The first percentage is the complement of the second in each row.

The file verifies the 17 percentage point shift and positive representation of both orientations in both conditions. Two inputs that are compatible with the same single orientation prevent a deterministic inference of the condition from that orientation. The converse fails as well. This argument permits statistical information. It concerns the support of the two fitted populations, not a literal sample of 100 heads, a trajectory, or the multiplicity of a whole muscle ensemble. The measurements and their uncertainty estimates come from the paper.

## 4. Myosin mechanochemistry and Hill’s muscle theory (§261.5)

[Hill.lean](R2D/Hill.lean) keeps force, speed and power as potentially different types. Its product maps a force and a speed to a power. Write $G=F_0-F$ in the equivalent form $F_0=G+F$. Distribute the product over sums on either side. Adding $(F+a_H)b_H$ to both sides and cancelling it in reverse proves

$$
G b_H=(F+a_H)V \quad\Longleftrightarrow\quad
(F+a_H)(V+b_H)=(F_0+a_H)b_H.
$$

The file separately substitutes $b_H=dr$, splits the power into $FV$ and $a_HV$, and treats the isometric condition. At zero force gap, the product with any local speed is zero. If multiplication by $F+a_H$ can yield zero only at zero velocity, then $V=0$. Both shortening-associated terms vanish. This does not require $dr=0$ or imply that all heat production vanishes.

The algebra assumes distributivity, associative addition of forces, cancellation of a common power term and the zero-product conditions stated in the relevant theorems. The file includes a concrete natural-number instance of the rearrangement in fixed units. The general proof uses the stated laws directly. The empirical law and its calibration are inputs from Hill (1938), Baker and Thomas (2000), Part II §§11.24–11.25 and Addendum 165 §165.8. Lean does not infer a force law or kinetic rate from the EPR percentages. The wider physical descriptions in §261.6 refer to the canon.

## Verification

The five modules contain 45 named theorems and supporting lemmas. The [audit](Audit.lean) checks transitive logical dependencies with Lean's `#print axioms`. The verifier rejects proof placeholders, custom axioms and dependencies beyond Lean’s standard logical principles. Consult [verification/axioms.txt](verification/axioms.txt) for each declaration. The count includes intermediate lemmas.
