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
  for n in [`FiveSeedForest.sli_key, `FiveSeedForest.sli_full, `FiveSeedForest.sli_transfer, `FiveSeedForest.sli_reject, `FiveSeedForest.sli_cover, `FiveSeedForest.sli_ready_a, `FiveSeedForest.sli_ready_b, `FiveSeedForest.sli_ready_c, `FiveSeedForest.sli_ready_d, `FiveSeedForest.sli_ready_e, `FiveSeedForest.sli_ready_f, `FiveSeedForest.sli_ready_g, `FiveSeedForest.sli_ready_h, `FiveSeedForest.sli_ready_i, `FiveSeedForest.sli_ready, `FiveSeedForest.sli_a, `FiveSeedForest.sli_b, `FiveSeedForest.sli_d, `FiveSeedForest.sli_e, `FiveSeedForest.sli_f, `FiveSeedForest.sli_g, `FiveSeedForest.sli_h, `FiveSeedForest.sli_i, `FiveSeedForest.sli_join, `FiveSeedForest.sli_bin_0, `FiveSeedForest.sli_bin_1, `FiveSeedForest.sli_bin_2, `FiveSeedForest.sli_bin_3, `FiveSeedForest.sli_bin_4, `FiveSeedForest.sli_root, `FiveSeedForest.sli_c, `FiveSeedForest.sli_checks, `FiveSeedForest.sli_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
