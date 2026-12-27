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
  for n in [`FiveSeedForest.eld_mode, `FiveSeedForest.eld_split, `FiveSeedForest.eld_upper, `FiveSeedForest.eld_credit, `FiveSeedForest.eld_unit, `FiveSeedForest.eld_other, `FiveSeedForest.eld_price, `FiveSeedForest.eld_ledger, `FiveSeedForest.eld_support_forty_one, `FiveSeedForest.eld_rows_forty_one, `FiveSeedForest.eld_order_forty_one, `FiveSeedForest.eld_sum_forty_one, `FiveSeedForest.eld_excess_forty_one, `FiveSeedForest.eld_support_low, `FiveSeedForest.eld_rows_low, `FiveSeedForest.eld_order_low, `FiveSeedForest.eld_sum_low, `FiveSeedForest.eld_excess_low, `FiveSeedForest.eld_support_fifty_three, `FiveSeedForest.eld_rows_fifty_three, `FiveSeedForest.eld_order_fifty_three, `FiveSeedForest.eld_sum_fifty_three, `FiveSeedForest.eld_excess_fifty_three, `FiveSeedForest.eld_excess, `FiveSeedForest.eld_unlisted, `FiveSeedForest.eld_remainder, `FiveSeedForest.eld_tail, `FiveSeedForest.eld_gt, `FiveSeedForest.eld_core, `FiveSeedForest.eld_listed, `FiveSeedForest.eld_exchange, `FiveSeedForest.eld_bound, `FiveSeedForest.eld_floor, `FiveSeedForest.eld_test, `FiveSeedForest.eld_forced, `FiveSeedForest.eld_full, `FiveSeedForest.eld_support, `FiveSeedForest.eld_common, `FiveSeedForest.eld_low, `FiveSeedForest.eld_exhausted, `FiveSeedForest.eld_complete, `FiveSeedForest.emi_strip, `FiveSeedForest.emi_div, `FiveSeedForest.emi_split, `FiveSeedForest.emi_empty, `FiveSeedForest.emi_same, `FiveSeedForest.emi_swap, `FiveSeedForest.emi_cap, `FiveSeedForest.emi_euler, `FiveSeedForest.emi_ledger, `FiveSeedForest.emi_support, `FiveSeedForest.emi_rows, `FiveSeedForest.emi_residues, `FiveSeedForest.emi_order, `FiveSeedForest.emi_sum, `FiveSeedForest.emi_excess, `FiveSeedForest.emi_remainder, `FiveSeedForest.emi_tail, `FiveSeedForest.emi_gap, `FiveSeedForest.emi_forced, `FiveSeedForest.emi_upper, `FiveSeedForest.emi_373, `FiveSeedForest.emi_1801, `FiveSeedForest.emi_complete, `FiveSeedForest.erm_nn, `FiveSeedForest.erm_image, `FiveSeedForest.erm_covered, `FiveSeedForest.erm_count, `FiveSeedForest.erm_add, `FiveSeedForest.erm_step, `FiveSeedForest.erm_adjust, `FiveSeedForest.erm_forest, `FiveSeedForest.erm_keys, `FiveSeedForest.erm_gain, `FiveSeedForest.erm_size, `FiveSeedForest.erm_cover_test, `FiveSeedForest.erm_cap_test, `FiveSeedForest.erm_key_test, `FiveSeedForest.erm_edge_test, `FiveSeedForest.erm_short, `FiveSeedForest.erm_limit, `FiveSeedForest.erm_num, `FiveSeedForest.erm_baseline, `FiveSeedForest.erm_gt, `FiveSeedForest.erm_miss, `FiveSeedForest.erm_tail, `FiveSeedForest.erm_key_eq, `FiveSeedForest.erm_compare, `FiveSeedForest.erm_terminal_bound, `FiveSeedForest.erm_card, `FiveSeedForest.erm_mode, `FiveSeedForest.erm_complete, `FiveSeedForest.erm_dyadic_table, `FiveSeedForest.erm_base_cost, `FiveSeedForest.erm_small_cost, `FiveSeedForest.erm_total_cost, `FiveSeedForest.erm_dyadic, `FiveSeedForest.erm_large_count, `FiveSeedForest.eys_credit, `FiveSeedForest.eys_gain, `FiveSeedForest.eys_cap, `FiveSeedForest.eys_key, `FiveSeedForest.eys_edge, `FiveSeedForest.eys_num, `FiveSeedForest.eys_binary, `FiveSeedForest.eys_mode, `FiveSeedForest.eys_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
