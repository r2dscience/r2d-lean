import R2D247
import Lean

open Lean Elab Command

run_cmd do
  let sources := [`R2D245.Selections, `R2D246.Panels, `R2D247.Consequences, `R2D247.Inverse, `R2D247.Multiplicity, `R2D247.PrimeBase, `R2D247.PrimeFlip, `R2D247.Profiles, `R2D247.Reciprocity, `R2D247.Samples, `R2D247.TwoReadings]
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  let header := (← getEnv).header
  let mut seen := 0
  let mut checked := 0
  for modName in header.moduleNames, data in header.moduleData do
    unless sources.contains modName do continue
    seen := seen + 1
    for c in data.constants do
      if let .axiomInfo v := c then
        unless v.isUnsafe && c.name.isInternal do
          throwError "unexpected axiom {c.name}"
      unless c.isTheorem do continue
      let deps ← Lean.collectAxioms c.name
      for d in deps do
        unless allowed.contains d do throwError "unapproved {d} in {c.name}"
      checked := checked + 1
      let label := (privateToUserName? c.name).getD c.name
      IO.println s!"{modName}  {label}  {deps.toList}"
  unless seen == sources.length do throwError "missing a source module"
  IO.println s!"PASS. {seen} modules and {checked} theorems including generated declarations."
  IO.println "All theorem dependencies use at most propext, Quot.sound and Classical.choice."
