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
  for n in [`FiveSeedForest.vls_product_mod, `FiveSeedForest.vls_row_card, `FiveSeedForest.vls_subset, `FiveSeedForest.vls_layer_card, `FiveSeedForest.vls_both_card, `FiveSeedForest.vls_joint_subset, `FiveSeedForest.vls_joint_card, `FiveSeedForest.vls_power, `FiveSeedForest.vls_grade, `FiveSeedForest.vls_difference, `FiveSeedForest.vls_nonzero, `FiveSeedForest.vls_cross, `FiveSeedForest.vls_positive_size, `FiveSeedForest.vls_positive, `FiveSeedForest.vls_data, `FiveSeedForest.vls_data_nineteen, `FiveSeedForest.vls_split, `FiveSeedForest.vls_mod, `FiveSeedForest.vls_sign, `FiveSeedForest.vls_sum, `FiveSeedForest.vls_parity, `FiveSeedForest.vls_upper, `FiveSeedForest.vls_exclude, `FiveSeedForest.vls_negative_size, `FiveSeedForest.vls_negative, `FiveSeedForest.vls_rebuild, `FiveSeedForest.vls_result, `FiveSeedForest.vls_word, `FiveSeedForest.vls_mem, `FiveSeedForest.vls_height, `FiveSeedForest.vls_uniform, `FiveSeedForest.vls_uniform_wide, `FiveSeedForest.vls_standard_rate, `FiveSeedForest.vls_wide_rate, `FiveSeedForest.vls_small, `FiveSeedForest.vls_full, `FiveSeedForest.vls_window, `FiveSeedForest.vls_at_256, `FiveSeedForest.vls_examples] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
