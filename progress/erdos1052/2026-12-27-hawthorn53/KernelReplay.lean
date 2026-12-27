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
  for n in [`FiveSeedForest.haw_00, `FiveSeedForest.haw_01, `FiveSeedForest.haw_02, `FiveSeedForest.haw_03, `FiveSeedForest.haw_04, `FiveSeedForest.haw_05, `FiveSeedForest.haw_06, `FiveSeedForest.haw_07, `FiveSeedForest.haw_08, `FiveSeedForest.haw_09, `FiveSeedForest.haw_10, `FiveSeedForest.haw_11, `FiveSeedForest.haw_12, `FiveSeedForest.haw_13, `FiveSeedForest.haw_14, `FiveSeedForest.haw_15, `FiveSeedForest.haw_16, `FiveSeedForest.haw_17, `FiveSeedForest.haw_18, `FiveSeedForest.haw_19, `FiveSeedForest.haw_20, `FiveSeedForest.haw_21, `FiveSeedForest.haw_22, `FiveSeedForest.haw_23, `FiveSeedForest.haw_24, `FiveSeedForest.haw_25, `FiveSeedForest.haw_26, `FiveSeedForest.haw_27, `FiveSeedForest.haw_28, `FiveSeedForest.haw_29, `FiveSeedForest.haw_30, `FiveSeedForest.haw_31, `FiveSeedForest.haw_32, `FiveSeedForest.haw_33, `FiveSeedForest.haw_34, `FiveSeedForest.haw_35, `FiveSeedForest.haw_36, `FiveSeedForest.haw_37, `FiveSeedForest.haw_38, `FiveSeedForest.haw_39, `FiveSeedForest.haw_40, `FiveSeedForest.haw_41, `FiveSeedForest.haw_cover, `FiveSeedForest.haw_tests, `FiveSeedForest.haw_empty, `FiveSeedForest.haw_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
