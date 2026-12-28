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
  for n in [`FiveSeedForest.mnx_00, `FiveSeedForest.mnx_01, `FiveSeedForest.mnx_02, `FiveSeedForest.mnx_03, `FiveSeedForest.mnx_04, `FiveSeedForest.mnx_05, `FiveSeedForest.mnx_06, `FiveSeedForest.mnx_07, `FiveSeedForest.mnx_08, `FiveSeedForest.mnx_09, `FiveSeedForest.mnx_10, `FiveSeedForest.mnx_11, `FiveSeedForest.mnx_12, `FiveSeedForest.mnx_13, `FiveSeedForest.mnx_14, `FiveSeedForest.mnx_15, `FiveSeedForest.mnx_16, `FiveSeedForest.mnx_17, `FiveSeedForest.mnx_18, `FiveSeedForest.mnx_19, `FiveSeedForest.mnx_20, `FiveSeedForest.mnx_21, `FiveSeedForest.mnx_22, `FiveSeedForest.mnx_23, `FiveSeedForest.mnx_24, `FiveSeedForest.mnx_25, `FiveSeedForest.mnx_26, `FiveSeedForest.mnx_27, `FiveSeedForest.mnx_28, `FiveSeedForest.mnx_29, `FiveSeedForest.mnx_30, `FiveSeedForest.mnx_31, `FiveSeedForest.mnx_32, `FiveSeedForest.mnx_33, `FiveSeedForest.mnx_34, `FiveSeedForest.mnx_35, `FiveSeedForest.mnx_36, `FiveSeedForest.mnx_37, `FiveSeedForest.mnx_38, `FiveSeedForest.mnx_39, `FiveSeedForest.mnx_40, `FiveSeedForest.mnx_41, `FiveSeedForest.mnx_42, `FiveSeedForest.mnx_43, `FiveSeedForest.mnx_44, `FiveSeedForest.mnx_45, `FiveSeedForest.mnx_46, `FiveSeedForest.mnx_47, `FiveSeedForest.mnx_48, `FiveSeedForest.mnx_49, `FiveSeedForest.mnx_50, `FiveSeedForest.mnx_51, `FiveSeedForest.mnx_52, `FiveSeedForest.mnx_53, `FiveSeedForest.mnx_54, `FiveSeedForest.mnx_55, `FiveSeedForest.mnx_56, `FiveSeedForest.mnx_57, `FiveSeedForest.mnx_58, `FiveSeedForest.mnx_59, `FiveSeedForest.mnx_60, `FiveSeedForest.mnx_61, `FiveSeedForest.mnx_62, `FiveSeedForest.mnx_63, `FiveSeedForest.mnx_64, `FiveSeedForest.mnx_65, `FiveSeedForest.mnx_66, `FiveSeedForest.mnx_67, `FiveSeedForest.mnx_68, `FiveSeedForest.mnx_69, `FiveSeedForest.mnx_70, `FiveSeedForest.mnx_71, `FiveSeedForest.mnx_72, `FiveSeedForest.mnx_73, `FiveSeedForest.mnx_74, `FiveSeedForest.mnx_75, `FiveSeedForest.mnx_76, `FiveSeedForest.mnx_77, `FiveSeedForest.mnx_78, `FiveSeedForest.mnx_79, `FiveSeedForest.mnx_80, `FiveSeedForest.mnx_81, `FiveSeedForest.mnx_82, `FiveSeedForest.mnx_83, `FiveSeedForest.mnx_84, `FiveSeedForest.mnx_low, `FiveSeedForest.mnx_high, `FiveSeedForest.mnx_cover, `FiveSeedForest.mnx_tests, `FiveSeedForest.mnx_classify, `FiveSeedForest.mnx_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
