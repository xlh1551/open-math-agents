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
  for n in [`FiveSeedForest.cym_walk, `FiveSeedForest.cym_valid, `FiveSeedForest.cym_flags, `FiveSeedForest.cym_part0, `FiveSeedForest.cym_part1, `FiveSeedForest.cym_part2, `FiveSeedForest.cym_part3, `FiveSeedForest.cym_part4, `FiveSeedForest.cym_heavy, `FiveSeedForest.cym_check, `FiveSeedForest.cyp_actual, `FiveSeedForest.cyp_away, `FiveSeedForest.cyp_residual, `FiveSeedForest.cyp_no373, `FiveSeedForest.cyp_sharp, `FiveSeedForest.cyp_low_one, `FiveSeedForest.cyp_smooth, `FiveSeedForest.cyp_pure, `FiveSeedForest.cyp_53, `FiveSeedForest.cyp_large_y, `FiveSeedForest.cyp_short_y, `FiveSeedForest.cyp_debit_mono, `FiveSeedForest.cyp_tokens, `FiveSeedForest.cyp_many, `FiveSeedForest.cyp_uniform, `FiveSeedForest.cyp_pure_product, `FiveSeedForest.cyp_available, `FiveSeedForest.cyp_support, `FiveSeedForest.cyp_rest_two, `FiveSeedForest.cyp_low_two, `FiveSeedForest.cym_exclude, `FiveSeedForest.cym_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
