import Lean
import R2DSpectral

/-! Check all public, private and generated project theorems. Use Lean's
axiom traversal with shared state so each dependency is visited once.
Reject project logical axioms even when unused. As in Part I, the scanner
recognizes internal unsafe declarations emitted by the Lean compiler. The
dependency check below never exempts one of these from the allowlist. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut internals := 0
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    if !(`R2DSpectral).isPrefixOf modName then continue
    modules := modules + 1
    for info in modData.constants do
      match info with
      | .axiomInfo v =>
        if !(v.isUnsafe && info.name.isInternal) then
          throwError "Project logical axiom {info.name} in {modName}"
        internals := internals + 1
      | .thmInfo _ =>
        count := count + 1
        let (_, next) := ((CollectAxioms.collect info.name).run env).run state
        state := next
      | _ => pure ()
  if modules != 18 then throwError "Unexpected import count {modules}"
  logInfo m!"{modules} modules including the root. {internals} internal unsafe compiler declarations."
  if count == 0 then throwError "No R2DSpectral theorems"
  for n in [`R2DSpectral.Whole.Tower.projection, `R2DSpectral.Whole.Tower.exclusion,
      `R2DSpectral.Extrema.upper_formula, `R2DSpectral.Extrema.lower_formula,
      `R2DSpectral.Extrema.unique_iff, `R2DSpectral.RankExample.both_costs,
      `R2DSpectral.ParityConverse.classification, `R2DSpectral.ParityConverse.eight_all_counts,
      `R2DSpectral.ParityConverse.reverse_first, `R2DSpectral.ParityConverse.coefficient_unique,
      `R2DSpectral.Switches.eight_proper_assignments, `R2DSpectral.Integers.rational_iff_balanced] do
    unless state.visited.contains n do throwError "Missing theorem {n}"
  for ax in state.axioms do
    unless [`propext, `Quot.sound, `Classical.choice].contains ax do
      throwError "Unapproved dependency {ax}"
  logInfo m!"Checked {count} project theorem declarations including generated lemmas."
  logInfo m!"Axioms used: {(state.axioms.map toString).qsort (· < ·)}"
