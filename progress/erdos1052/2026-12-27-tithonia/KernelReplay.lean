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
  for n in [`FiveSeedForest.tth_next_a, `FiveSeedForest.tth_next_b, `FiveSeedForest.tth_trace, `FiveSeedForest.tth_norm, `FiveSeedForest.tth_quad, `FiveSeedForest.tth_power, `FiveSeedForest.tth_increase, `FiveSeedForest.tth_nonzero, `FiveSeedForest.tth_root, `FiveSeedForest.tth_valuation, `FiveSeedForest.tth_scale, `FiveSeedForest.tth_obstruction, `FiveSeedForest.tth_defect, `FiveSeedForest.tth_compare, `FiveSeedForest.tth_exponential, `FiveSeedForest.tth_spacing, `FiveSeedForest.tth_multiplier, `FiveSeedForest.tth_slack, `FiveSeedForest.tth_encode, `FiveSeedForest.tth_index, `FiveSeedForest.tth_window, `FiveSeedForest.tth_signed, `FiveSeedForest.tth_order, `FiveSeedForest.tth_negative, `FiveSeedForest.tth_divisor, `FiveSeedForest.tth_high, `FiveSeedForest.tth_row_card, `FiveSeedForest.tth_band_card, `FiveSeedForest.tth_geo, `FiveSeedForest.tth_tail_card, `FiveSeedForest.tth_lower_rows, `FiveSeedForest.tth_positive_rows, `FiveSeedForest.tth_pair_card, `FiveSeedForest.tth_sum, `FiveSeedForest.tth_all_card, `FiveSeedForest.tth_all_mem, `FiveSeedForest.tth_finish, `FiveSeedForest.tth_mem, `FiveSeedForest.tth_contains, `FiveSeedForest.tth_cover, `FiveSeedForest.tth_budget, `FiveSeedForest.tth_close_256, `FiveSeedForest.tth_all_close, `FiveSeedForest.tth_all_256, `FiveSeedForest.tth_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
