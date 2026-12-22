import Lean
import R2DATG

/-! Check the dependencies of each theorem, including private supporting results.
Lean generates additional theorems for definitions and pattern matching. -/
open Lean in
run_cmd do
  let mut count := 0
  let mut used : NameSet := {}
  for (n, info) in (← getEnv).constants do
    if (`R2DATG).isPrefixOf (privateToUserName n) then
      if let .thmInfo _ := info then
        count := count + 1
        for ax in ← collectAxioms n do
          unless [`propext, `Quot.sound, `Classical.choice].contains ax do
            throwError "Unapproved dependency in {n}: {ax}"
          used := used.insert ax
  if count == 0 then throwError "No R2DATG declarations found"
  logInfo m!"Checked {count} theorem declarations including generated lemmas. Axioms used: {used.toList}"

