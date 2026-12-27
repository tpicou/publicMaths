import ReadIntermittent
import replay
import Lean.Util.CollectAxioms

/-! Check every declaration from the project and its vendored proofs, including
unused results and definitions outside the usual namespaces. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let origin := env.getModuleIdxFor? name |>.bind (env.header.modules[·]?)
      |>.map (·.module.toString)
    if origin.any fun mod => "Maths.".isPrefixOf mod || "OAI.".isPrefixOf mod ||
        mod == "ReadIntermittent" || mod == "replay" then
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      declarations := declarations + 1
      if info.isTheorem then theorems := theorems + 1
  if theorems == 0 then throwError "No project theorems were audited"
  logInfo m!"Checked {declarations} declarations, including {theorems} theorems. Standard axioms only."
