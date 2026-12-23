import Resolution
import Lean

/-!
Audit every theorem in the new research modules and the imported local
sources. Traverse the union of theorem dependencies once using Lean's
standard axiom collector. Include the generated helper declarations.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let hd := env.header
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut targets : Array Name := #[]
  let mut fresh := 0
  let mut mods := 0
  for modName in hd.moduleNames, data in hd.moduleData do
    let research := (`Resolution).isPrefixOf modName
    unless research || (`R2D187).isPrefixOf modName || (`R2DPartI).isPrefixOf modName do continue
    mods := mods + 1
    for c in data.constants do
      if let .axiomInfo a := c then
        unless a.isUnsafe && c.name.isInternal do
          throwError "Unexpected logical axiom {c.name} in {modName}"
      unless c.isTheorem do continue
      targets := targets.push c.name
      if research then
        fresh := fresh + 1
        if !c.name.isInternal && !isPrivateName c.name then
          IO.println s!"checked {c.name}"
  if fresh == 0 then throwError "No new theorems"
  let collect : CollectAxioms.M Unit := targets.forM CollectAxioms.collect
  let (_, s) := (collect.run env).run {}
  for d in s.axioms do
    unless allowed.contains d do
      throwError "Forbidden dependency {d}"
  IO.println s!"Imported project modules including aggregate = {mods}"
  IO.println s!"Audited declarations including generated helpers = {targets.size}"
  IO.println s!"Declarations in the new modules including helpers = {fresh}"
  for d in s.axioms do
    IO.println s!"Dependency {d}"
  IO.println "PASS. No project axioms or unexpected transitive proof dependencies."
