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
  for n in [`FiveSeedForest.whg_half, `FiveSeedForest.whg_span, `FiveSeedForest.whg_power, `FiveSeedForest.whg_small, `FiveSeedForest.whg_positive_sign, `FiveSeedForest.whg_negative_sign, `FiveSeedForest.whg_positive, `FiveSeedForest.whg_data, `FiveSeedForest.whg_data_five, `FiveSeedForest.whg_negative, `FiveSeedForest.whg_lift_card, `FiveSeedForest.whg_factor, `FiveSeedForest.whg_lift_mem, `FiveSeedForest.whg_result_card, `FiveSeedForest.whg_row_card, `FiveSeedForest.whg_subset, `FiveSeedForest.whg_layer_card, `FiveSeedForest.whg_both_card, `FiveSeedForest.whg_joint_subset, `FiveSeedForest.whg_joint_card, `FiveSeedForest.whg_result, `FiveSeedForest.whg_rebuild, `FiveSeedForest.whg_record, `FiveSeedForest.whg_word, `FiveSeedForest.whg_mem, `FiveSeedForest.whg_height, `FiveSeedForest.whg_uniform, `FiveSeedForest.whg_uniform_wide, `FiveSeedForest.whg_standard_rate, `FiveSeedForest.whg_wide_rate, `FiveSeedForest.whg_full, `FiveSeedForest.whg_window, `FiveSeedForest.whg_at_256, `FiveSeedForest.whg_examples] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
