# R²D • Exact replacement through successive changes

A Lean 4 companion to [Addendum 181, §§181.1–2 and Appendix A](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-181-simulation-and-recursive-replacement.html). This is a working formalization, separate from the canon.

## The result in plain language

With the light off, the switches could both be down or both be up. Reversing either switch changes the light in exactly the same way from either starting position. That agreement lasts through every finite sequence of reversals. The simulation needs just two states, on and off.

Now allow one more instruction, *set the downstairs switch down*. Starting with both down, the light stays off. Starting with both up, the light turns on. The same instruction has distinguished two arrangements that previously counted as one.

To see why all four arrangements are required, read the light now and after the new instruction. The second reading gives the original upstairs position. The first tells whether the original positions agreed. Together they recover both original positions.

| Original downstairs | Original upstairs | Light now | After setting downstairs down |
|---|---|---|---|
| Down | Down | Off | Off |
| Down | Up | On | On |
| Up | Down | On | Off |
| Up | Up | Off | On |

Every row has a different pair of readings. If a model ever merged two rows at initialization, its predictions for at least one of these readings would be wrong. The proof also constructs models attaining both bounds.

## How to check it

The package uses Lean 4.19.0 and its bundled standard library. No Mathlib checkout is needed. Install [Lean with Elan](https://lean-lang.org/install/) if needed. Open a terminal in the extracted folder containing `lean-toolchain`. Run each line in order.

```sh
lean --version
lean -DwarningAsError=true R2D181.lean
lake build
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The standalone source check and the ten tests succeed silently. The last command prints theorem signatures and the axiom report. Compare it with the included `audit.txt`. The file `R2D181.lean` also runs by itself wherever Lean 4.19.0 is selected.

## What to inspect

Start with the definitions of `System`, `Same` and `Exact`. A system has deterministic changes and a current reading. All initial states and all finite instruction lists are allowed. The empty list includes the initial reading. Every prefix is itself a list, so readings must agree at every stage. The model receives an initial encoding and the instructions. Any memory it keeps is part of its state.

| Statement in the source | What the proof establishes |
|---|---|
| `R2D.stable_iff_update` | Equations (181.1) and (181.2) are equivalent for a prescribed retained value. The update may be arbitrary on values never attained. |
| `R2D.stable_predicts` | The update preserves the prescribed value over every finite sequence. |
| `R2D.can_merge_iff` | Two starting states can share a model state exactly when every allowed finite experiment gives the same reading from both. |
| `R2D.profile_exact` and `R2D.profiles_covered` | Grouping by all future readings gives an exact model. Every exact model covers those groups. This is an existence result. An infinite family of readings need not be effectively computable. |
| `R2D.Stairs.old_experiments_preserved` | All experiments using only reversals keep their original answers when the new instruction is added. |
| `R2D.Stairs.reversal_class` and `R2D.Stairs.extended_class` | The indistinguishable classes are first the two light readings, then the four switch positions. |
| `R2D.Stairs.with_movement` | An extra observation of whether a switch actually moved permits a one-step update of the light. Supplying this observation changes the model's inputs. |
| `R2D.Stairs.least_presentations` | The two canonical models are exact. Each state type injects into the state type of every competing exact model, including infinite ones. |
| `R2D.Stairs.addendum181` | The minimum finite state counts are exactly two and four. Both constructions and lower bounds are checked. |

The lower bounds assume only agreement of observable results. A competing model can store any encoding and update it however it likes. The proofs do not assume that its internal state tracks the physical switches.

## Audit and scope

The source contains 28 named theorems, including intermediate results. The separate test file has 10 checked examples. The proofs use no placeholders, user-declared axioms or native evaluation shortcuts.

Lean 4.19.0 reports no axiom dependencies for the direct minimality theorem `least_presentations`. The separate numerical theorem `addendum181` uses propositional extensionality (`propext`) and quotient soundness (`Quot.sound`). The general proof that an update exists for a prescribed stable reading also uses `Classical.choice` to select representatives. The numerical proof does not need this choice.

The general construction uses the familiar equivalence of states with identical observable behavior. The R²D interpretation is that changing the permitted comparison changes which realizations can count as one. The formal claims concern the specified deterministic systems. Applying them to other physical systems requires a justified choice of states, allowed changes and readings.
