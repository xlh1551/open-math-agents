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
  for n in [`FiveSeedForest.kyr_00, `FiveSeedForest.kyr_01, `FiveSeedForest.kyr_02, `FiveSeedForest.kyr_03, `FiveSeedForest.kyr_04, `FiveSeedForest.kyr_05, `FiveSeedForest.kyr_06, `FiveSeedForest.kyr_07, `FiveSeedForest.kyr_08, `FiveSeedForest.kyr_09, `FiveSeedForest.kyr_10, `FiveSeedForest.kyr_11, `FiveSeedForest.kyr_12, `FiveSeedForest.kyr_13, `FiveSeedForest.kyr_14, `FiveSeedForest.kyr_15, `FiveSeedForest.kyr_16, `FiveSeedForest.kyr_17, `FiveSeedForest.kyr_18, `FiveSeedForest.kyr_19, `FiveSeedForest.kyr_20, `FiveSeedForest.kyr_21, `FiveSeedForest.kyr_22, `FiveSeedForest.kyr_23, `FiveSeedForest.kyr_24, `FiveSeedForest.kyr_25, `FiveSeedForest.kyr_26, `FiveSeedForest.kyr_27, `FiveSeedForest.kyr_28, `FiveSeedForest.kyr_29, `FiveSeedForest.kyr_30, `FiveSeedForest.kyr_31, `FiveSeedForest.kyr_32, `FiveSeedForest.kyr_33, `FiveSeedForest.kyr_cover, `FiveSeedForest.kyr_tests, `FiveSeedForest.kyr_empty, `FiveSeedForest.kyr_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
