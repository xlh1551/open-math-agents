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
  for n in [`FiveSeedForest.ast_index, `FiveSeedForest.ast_order, `FiveSeedForest.ast_53, `FiveSeedForest.ast_pay, `FiveSeedForest.ast_price, `FiveSeedForest.ast_exact, `FiveSeedForest.ast_range, `FiveSeedForest.ast_ratio, `FiveSeedForest.ast_free, `FiveSeedForest.ast_short, `FiveSeedForest.ast_child, `FiveSeedForest.ast_unique, `FiveSeedForest.ast_cut, `FiveSeedForest.ast_extract, `FiveSeedForest.ast_no_parent, `FiveSeedForest.ast_terminal, `FiveSeedForest.ast_weights, `FiveSeedForest.ast_deficit, `FiveSeedForest.ast_initial, `FiveSeedForest.ast_erase, `FiveSeedForest.ast_piece, `FiveSeedForest.ast_rate, `FiveSeedForest.ast_half, `FiveSeedForest.ast_cases, `FiveSeedForest.ast_clear, `FiveSeedForest.ast_table, `FiveSeedForest.ast_cross, `FiveSeedForest.ast_head, `FiveSeedForest.ast_inject, `FiveSeedForest.ast_loss, `FiveSeedForest.ast_tail, `FiveSeedForest.ast_small_left, `FiveSeedForest.ast_trim, `FiveSeedForest.ast_sift, `FiveSeedForest.ast_small_div, `FiveSeedForest.ast_alone, `FiveSeedForest.ast_both, `FiveSeedForest.ast_pure_high, `FiveSeedForest.ast_rest, `FiveSeedForest.ast_low_tail, `FiveSeedForest.ast_nonneg, `FiveSeedForest.ast_upper_piece, `FiveSeedForest.ast_lower_piece, `FiveSeedForest.ast_low, `FiveSeedForest.ast_frontier, `FiveSeedForest.ast_pair, `FiveSeedForest.ast_sharp, `FiveSeedForest.ast_last, `FiveSeedForest.ast_no_one, `FiveSeedForest.ast_result, `FiveSeedForest.ast_complete, `FiveSeedForest.ast_beyond, `FiveSeedForest.ast_two, `FiveSeedForest.ast_three] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
