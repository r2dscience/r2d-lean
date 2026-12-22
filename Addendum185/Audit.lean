import R2DProofs
import Lean

/-!
Audit all theorems emitted by this project's Lean modules. Inspect transitive
dependencies using Lean's own collectAxioms. Fail on any axiom outside the
standard allowlist or any project axiom in Lean's logic. Lean 4.19 emits internal unsafe
compiler declarations for lambda lifting and specializations. These are
not logical premises. No such name may occur in a proof's dependencies.
This file is not imported by the proofs.
-/

open Lean Elab Command

run_cmd do
  let header := (← getEnv).header
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut added := 0
  let mut modules := 0
  let mut independent := 0
  for modName in header.moduleNames, modData in header.moduleData do
    if !(`R2DPartI).isPrefixOf modName && !(`R2DProofs).isPrefixOf modName then continue
    modules := modules + 1
    for c in modData.constants do
      if let .axiomInfo v := c then
        if v.isUnsafe && c.name.isInternal then continue
        throwError "Project axiom {c.name} in {modName}"
      unless c.isTheorem do continue
      let deps ← Lean.collectAxioms c.name
      for d in deps do
        unless allowed.contains d do
          throwError "Forbidden dependency {d} in {c.name}"
      checked := checked + 1
      if (`R2DProofs).isPrefixOf modName then added := added + 1
      if deps.isEmpty then independent := independent + 1
      if !c.name.isInternal && !isPrivateName c.name then
        IO.println s!"{c.name}  {deps.toList}"
  if added == 0 then throwError "No project theorems checked"
  IO.println s!"Modules including root = {modules}"
  IO.println s!"Theorem declarations including generated helpers = {checked}"
  IO.println s!"Of these, in R2DProofs = {added}"
  IO.println s!"Declarations in that set with no axiom dependencies = {independent}"
  IO.println "PASS. No project logical axioms or proof dependencies outside propext, Quot.sound and Classical.choice."
