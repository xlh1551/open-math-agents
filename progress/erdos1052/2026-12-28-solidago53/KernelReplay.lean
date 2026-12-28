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
  for n in [`FiveSeedForest.sldx_3_00, `FiveSeedForest.sldx_3_01, `FiveSeedForest.sldx_3_02, `FiveSeedForest.sldx_3_03, `FiveSeedForest.sldx_3_04, `FiveSeedForest.sldx_3_05, `FiveSeedForest.sldx_3_06, `FiveSeedForest.sldx_3_07, `FiveSeedForest.sldx_3_08, `FiveSeedForest.sldx_3_09, `FiveSeedForest.sldx_3_10, `FiveSeedForest.sldx_3_11, `FiveSeedForest.sldx_3_12, `FiveSeedForest.sldx_3_13, `FiveSeedForest.sldx_3_14, `FiveSeedForest.sldx_3_15, `FiveSeedForest.sldx_3_16, `FiveSeedForest.sldx_3_17, `FiveSeedForest.sldx_3_18, `FiveSeedForest.sldx_3_19, `FiveSeedForest.sldx_2_00, `FiveSeedForest.sldx_2_01, `FiveSeedForest.sldx_2_02, `FiveSeedForest.sldx_2_03, `FiveSeedForest.sldx_2_04, `FiveSeedForest.sldx_2_05, `FiveSeedForest.sldx_2_06, `FiveSeedForest.sldx_2_07, `FiveSeedForest.sldx_2_08, `FiveSeedForest.sldx_2_09, `FiveSeedForest.sldx_2_10, `FiveSeedForest.sldx_2_11, `FiveSeedForest.sldx_2_12, `FiveSeedForest.sldx_2_13, `FiveSeedForest.sldx_2_14, `FiveSeedForest.sldx_2_15, `FiveSeedForest.sldx_2_16, `FiveSeedForest.sldx_2_17, `FiveSeedForest.sldx_2_18, `FiveSeedForest.sldx_2_19, `FiveSeedForest.sldx_2_20, `FiveSeedForest.sldx_2_21, `FiveSeedForest.sldx_2_22, `FiveSeedForest.sldx_2_23, `FiveSeedForest.sldx_2_24, `FiveSeedForest.sldx_1_00, `FiveSeedForest.sldx_1_01, `FiveSeedForest.sldx_1_02, `FiveSeedForest.sldx_1_03, `FiveSeedForest.sldx_1_04, `FiveSeedForest.sldx_1_05, `FiveSeedForest.sldx_1_06, `FiveSeedForest.sldx_1_07, `FiveSeedForest.sldx_1_08, `FiveSeedForest.sldx_1_09, `FiveSeedForest.sldx_1_10, `FiveSeedForest.sldx_1_11, `FiveSeedForest.sldx_1_12, `FiveSeedForest.sldx_1_13, `FiveSeedForest.sldx_1_14, `FiveSeedForest.sldx_1_15, `FiveSeedForest.sldx_1_16, `FiveSeedForest.sldx_1_17, `FiveSeedForest.sldx_1_18, `FiveSeedForest.sldx_1_19, `FiveSeedForest.sldx_1_20, `FiveSeedForest.sldx_1_21, `FiveSeedForest.sldx_1_22, `FiveSeedForest.sldx_0_00, `FiveSeedForest.sldx_0_01, `FiveSeedForest.sldx_0_02, `FiveSeedForest.sldx_0_03, `FiveSeedForest.sldx_0_04, `FiveSeedForest.sldx_0_05, `FiveSeedForest.sldx_0_06, `FiveSeedForest.sldx_0_07, `FiveSeedForest.sldx_0_08, `FiveSeedForest.sldx_0_09, `FiveSeedForest.sldx_0_10, `FiveSeedForest.sldx_0_11, `FiveSeedForest.sldx_0_12, `FiveSeedForest.sldx_0_13, `FiveSeedForest.sldx_0_14, `FiveSeedForest.sldx_tests3, `FiveSeedForest.sldx_tests2, `FiveSeedForest.sldx_tests1, `FiveSeedForest.sldx_tests0, `FiveSeedForest.sldx_cover, `FiveSeedForest.sldx_tests, `FiveSeedForest.sldx_high, `FiveSeedForest.sldx_keys, `FiveSeedForest.sldx_anchor, `FiveSeedForest.sldx_rows3, `FiveSeedForest.sldx_three, `FiveSeedForest.sldx_extra, `FiveSeedForest.sldx_subset, `FiveSeedForest.sldx_price, `FiveSeedForest.sldx_exception, `FiveSeedForest.sldx_cap, `FiveSeedForest.sldx_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
