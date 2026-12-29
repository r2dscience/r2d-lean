import R2D245.Balance
import R2D245.Completion
import R2D245.Orbit
import R2D245.Selections
import R2D246.Admissibility
import R2D246.Clocks
import R2D246.Panels
import R2D246.Universality
import Lean
open Lean Elab Command
run_cmd do
  let mods := [`R2D245.Balance, `R2D245.Completion, `R2D245.Orbit, `R2D245.Selections, `R2D246.Admissibility, `R2D246.Clocks, `R2D246.Panels, `R2D246.Universality]
  let allowed : List Name := [`propext,`Quot.sound,`Classical.choice]
  let header := (← getEnv).header
  let mut seen := 0
  let mut checked := 0
  for modName in header.moduleNames, data in header.moduleData do
    unless mods.contains modName do continue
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
  unless seen == mods.length do throwError "missing a source module"
  IO.println s!"PASS. {seen} modules and {checked} theorems including generated declarations."
  IO.println "All theorem dependencies use at most propext, Quot.sound and Classical.choice."
