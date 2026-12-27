import R2D216
import Lean
open Lean Elab Command
run_cmd do
  let mods := [`R2D216.Counts, `R2D214.Cycles, `R2D214.Joint, `R2D214.Matching, `R2D214.Records, `R2D214.Spectrum, `R2D214.Wholes, `R2D216.Adaptive, `R2D216.Certificate, `R2D216.Control, `R2D216.Discovery, `R2D216.Private, `R2D216.Threshold, `R2D216.Transfer]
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
