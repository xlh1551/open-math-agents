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
  for n in [`FiveSeedForest.snn_00, `FiveSeedForest.snn_01, `FiveSeedForest.snn_02, `FiveSeedForest.snn_03, `FiveSeedForest.snn_04, `FiveSeedForest.snn_05, `FiveSeedForest.snn_06, `FiveSeedForest.snn_07, `FiveSeedForest.snn_08, `FiveSeedForest.snn_09, `FiveSeedForest.snn_10, `FiveSeedForest.snn_11, `FiveSeedForest.snn_12, `FiveSeedForest.snn_13, `FiveSeedForest.snn_14, `FiveSeedForest.snn_15, `FiveSeedForest.snn_16, `FiveSeedForest.snn_17, `FiveSeedForest.snn_18, `FiveSeedForest.snn_19, `FiveSeedForest.snn_20, `FiveSeedForest.snn_21, `FiveSeedForest.snn_22, `FiveSeedForest.snn_23, `FiveSeedForest.snn_24, `FiveSeedForest.snn_25, `FiveSeedForest.snn_26, `FiveSeedForest.snn_27, `FiveSeedForest.snn_28, `FiveSeedForest.snn_29, `FiveSeedForest.snn_30, `FiveSeedForest.snn_tests, `FiveSeedForest.snn_cover, `FiveSeedForest.snn_pick, `FiveSeedForest.snn_band, `FiveSeedForest.snn_low, `FiveSeedForest.snn_high, `FiveSeedForest.snn_tail, `FiveSeedForest.snn_complete, `FiveSeedForest.snn_extra, `FiveSeedForest.snn_subset, `FiveSeedForest.snn_price, `FiveSeedForest.snn_equality] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
