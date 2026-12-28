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
  for n in [`FiveSeedForest.sccx_ready, `FiveSeedForest.sccx_join, `FiveSeedForest.sccx_bin_00, `FiveSeedForest.sccx_bin_01, `FiveSeedForest.sccx_bin_02, `FiveSeedForest.sccx_bin_03, `FiveSeedForest.sccx_bin_04, `FiveSeedForest.sccx_bin_05, `FiveSeedForest.sccx_bin_06, `FiveSeedForest.sccx_bin_07, `FiveSeedForest.sccx_bin_08, `FiveSeedForest.sccx_bin_09, `FiveSeedForest.sccx_bin_10, `FiveSeedForest.sccx_bin_11, `FiveSeedForest.sccx_bin_12, `FiveSeedForest.sccx_bin_13, `FiveSeedForest.sccx_bin_14, `FiveSeedForest.sccx_bin_15, `FiveSeedForest.sccx_bin_16, `FiveSeedForest.sccx_bin_17, `FiveSeedForest.sccx_bin_18, `FiveSeedForest.sccx_bin_19, `FiveSeedForest.sccx_bin_20, `FiveSeedForest.sccx_bin_21, `FiveSeedForest.sccx_bin_22, `FiveSeedForest.sccx_bin_23, `FiveSeedForest.sccx_bin_24, `FiveSeedForest.sccx_bin_25, `FiveSeedForest.sccx_bin_26, `FiveSeedForest.sccx_bin_27, `FiveSeedForest.sccx_bin_28, `FiveSeedForest.sccx_bin_29, `FiveSeedForest.sccx_root, `FiveSeedForest.sccx_test, `FiveSeedForest.sccx_unique, `FiveSeedForest.sccx_exclude, `FiveSeedForest.sccx_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
