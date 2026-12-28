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
  for n in [`FiveSeedForest.sgo_low_size, `FiveSeedForest.sgo_high_size, `FiveSeedForest.sgo_group, `FiveSeedForest.sgo_bounds, `FiveSeedForest.sgo_low_keys, `FiveSeedForest.sgo_apply, `FiveSeedForest.sgo_00, `FiveSeedForest.sgo_01, `FiveSeedForest.sgo_02, `FiveSeedForest.sgo_03, `FiveSeedForest.sgo_04, `FiveSeedForest.sgo_05, `FiveSeedForest.sgo_06, `FiveSeedForest.sgo_07, `FiveSeedForest.sgo_08, `FiveSeedForest.sgo_09, `FiveSeedForest.sgo_10, `FiveSeedForest.sgo_11, `FiveSeedForest.sgo_12, `FiveSeedForest.sgo_13, `FiveSeedForest.sgo_14, `FiveSeedForest.sgo_15, `FiveSeedForest.sgo_16, `FiveSeedForest.sgo_17, `FiveSeedForest.sgo_18, `FiveSeedForest.sgo_19, `FiveSeedForest.sgo_20, `FiveSeedForest.sgo_21, `FiveSeedForest.sgo_22, `FiveSeedForest.sgo_23, `FiveSeedForest.sgo_24, `FiveSeedForest.sgo_25, `FiveSeedForest.sgo_26, `FiveSeedForest.sgo_27, `FiveSeedForest.sgo_28, `FiveSeedForest.sgo_29, `FiveSeedForest.sgo_30, `FiveSeedForest.sgo_31, `FiveSeedForest.sgo_32, `FiveSeedForest.sgo_cover, `FiveSeedForest.sgo_tests, `FiveSeedForest.sgo_complete, `FiveSeedForest.sgo_anchor] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
