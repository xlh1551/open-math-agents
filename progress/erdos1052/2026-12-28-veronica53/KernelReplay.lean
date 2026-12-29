import Lean.Replay
import Lean.CoreM

open Lean

/- Recheck every proof in the selected modules in an environment built
   from the first file's upstream imports. Only ordinary .olean modules
   with no private sidecars are accepted in the selected list. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let first :: _ := args | throw <| IO.userError "No modules supplied"
  let initial ← readModuleDataParts #[← findOLean first.toName]
  let some (firstData, _) := initial[0]? | throw <| IO.userError "Missing first module"
  let imports := firstData.imports
  let mut env ← importModules imports {} 0
  let mut count := 0
  let mut proofs := 0
  let mut helpers := 0
  for file in args do
    let path ← findOLean file.toName
    if ← (OLeanLevel.private.adjustFileName path).pathExists then
      throw <| IO.userError s!"Unexpected sidecar for {file}"
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"Missing {file}"
    let mut entries := {}
    for ci in data.constants do
      -- The compiler generates a partial implementation for some recursive
      -- definitions. Exclude it entirely from the kernel environment.
      if ci.isPartial && ci.name.toString.endsWith "._unsafe_rec" && !ci.isTheorem && !ci.isAxiom then
        helpers := helpers+1
        continue
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"Unexpected declaration {ci.name}"
      if ci.isTheorem then proofs := proofs+1
      entries := entries.insert ci.name ci
      count := count+1
    env ← env.replay entries
    IO.println s!"Kernel checked {file} ({entries.size} constants)"
    (← IO.getStdout).flush
    for ci in data.constants do
      if !ci.isPartial then
        unless (env.toKernelEnv.find? ci.name).isSome do
          throw <| IO.userError s!"Missing kernel declaration {ci.name}"
  for n in [`FiveSeedForest.vrc_prime715827883, `FiveSeedForest.vrc_prime116131, `FiveSeedForest.vrc_prime25781083, `FiveSeedForest.vrc_prime5419, `FiveSeedForest.vrc_prime2932031007403, `FiveSeedForest.vrc_prime768614336404564651, `FiveSeedForest.vrc_prime7327657, `FiveSeedForest.vrc_prime11743, `FiveSeedForest.vrc_prime281833, `FiveSeedForest.vrc_prime8191, `FiveSeedForest.vrc_prime121369, `FiveSeedForest.vrc_prime22366891, `FiveSeedForest.vrc_prime201487636602438195784363, `FiveSeedForest.vrc_prime174763, `FiveSeedForest.vrc_prime104124649, `FiveSeedForest.vrc_prime92737, `FiveSeedForest.vrc_prime649657, `FiveSeedForest.vrc_prime699053, `FiveSeedForest.vrc_prime77158673929, `FiveSeedForest.vrc_lucas127, `FiveSeedForest.vrc_prime4506937, `FiveSeedForest.vrc_prime18717738334417, `FiveSeedForest.vrc_block_residue, `FiveSeedForest.vrc_block_step, `FiveSeedForest.vrc_badIndex, `FiveSeedForest.vrc_badIndex_divisor, `FiveSeedForest.vrc_odd_divisor_ne_two_mod_three, `FiveSeedForest.vrc_block_complement, `FiveSeedForest.vrc_index31, `FiveSeedForest.vrc_index37, `FiveSeedForest.vrc_index43, `FiveSeedForest.vrc_index61, `FiveSeedForest.vrc_index67, `FiveSeedForest.vrc_index79, `FiveSeedForest.vrc_stop5, `FiveSeedForest.vrc_stop439, `FiveSeedForest.vrc_stop877, `FiveSeedForest.vrc_stop1753, `FiveSeedForest.vrc_index73, `FiveSeedForest.vrc_index97, `FiveSeedForest.vrc_index103, `FiveSeedForest.vrc_index109, `FiveSeedForest.vrc_index127, `FiveSeedForest.vrc_index139, `FiveSeedForest.vrc_index151, `FiveSeedForest.vrc_index157, `FiveSeedForest.vrc_base_lower, `FiveSeedForest.vrc_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
