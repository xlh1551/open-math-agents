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
  for n in [`FiveSeedForest.mhn_sign, `FiveSeedForest.mhn_lower, `FiveSeedForest.mhn_upper, `FiveSeedForest.mhnPrior_quill_next, `FiveSeedForest.mhnPrior_quill_rows_0, `FiveSeedForest.mhnPrior_quill_rows_1, `FiveSeedForest.mhnPrior_quill_rows_2, `FiveSeedForest.mhnPrior_quill_rows_3, `FiveSeedForest.mhnPrior_quill_rows_4, `FiveSeedForest.mhnPrior_quill_rows_5, `FiveSeedForest.mhnPrior_quill_rows_6, `FiveSeedForest.mhnPrior_quill_rows_7, `FiveSeedForest.mhnPrior_quill_rows_8, `FiveSeedForest.mhnPrior_quill_rows_9, `FiveSeedForest.mhnPrior_quill_rows_10, `FiveSeedForest.mhnPrior_quill_rows_11, `FiveSeedForest.mhnPrior_quill_rows_12, `FiveSeedForest.mhnPrior_quill_rows_13, `FiveSeedForest.mhnPrior_quill_rows_14, `FiveSeedForest.mhnPrior_quill_rows_15, `FiveSeedForest.mhnPrior_quill_rows_16, `FiveSeedForest.mhnPrior_quill_rows_17, `FiveSeedForest.mhnPrior_quill_rows, `FiveSeedForest.mhnPrior_quill_total_weight, `FiveSeedForest.mhnPrior_quill_chunk, `FiveSeedForest.mhnPrior_quill_check, `FiveSeedForest.mhnPrior_quill_slice, `FiveSeedForest.mhnPrior_quill_sum, `FiveSeedForest.mhnPrior_quill_unfold, `FiveSeedForest.mhnPrior_quill_state, `FiveSeedForest.mhnPrior_quill_chain, `FiveSeedForest.mhnPrior_quill_path, `FiveSeedForest.mhnPrior_quill_mem, `FiveSeedForest.mhnPrior_quill_blank, `FiveSeedForest.mhnPrior_quill_put, `FiveSeedForest.mhnPrior_quill_strip, `FiveSeedForest.mhnPrior_quill_cover, `FiveSeedForest.mhnPrior_quill_card_step, `FiveSeedForest.mhnPrior_quill_scale, `FiveSeedForest.mhnPrior_quill_count, `FiveSeedForest.mhnPrior_quill_all_mem, `FiveSeedForest.mhnPrior_quill_all_count, `FiveSeedForest.mhnPrior_quinoa_path, `FiveSeedForest.mhn_row_card, `FiveSeedForest.mhn_level_card, `FiveSeedForest.mhn_prefix_mem, `FiveSeedForest.mhn_prefix_card, `FiveSeedForest.mhn_budget, `FiveSeedForest.mhn_row_failure, `FiveSeedForest.mhn_failure, `FiveSeedForest.mhn_scale, `FiveSeedForest.mhn_words, `FiveSeedForest.mhn_subset, `FiveSeedForest.mhn_count, `FiveSeedForest.mhn_height, `FiveSeedForest.mhn_standard_height, `FiveSeedForest.mhn_wide_height, `FiveSeedForest.mhn_standard_subset, `FiveSeedForest.mhn_standard_fixed, `FiveSeedForest.mhn_standard_card, `FiveSeedForest.mhn_wide_card, `FiveSeedForest.mhn_standard_rate, `FiveSeedForest.mhn_wide_rate, `FiveSeedForest.mhn_at_128, `FiveSeedForest.mhn_at_256, `FiveSeedForest.mhn_uniform, `FiveSeedForest.mhn_uniform_wide] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
