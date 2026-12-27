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
  for n in [`FiveSeedForest.arn_shifted_dvd, `FiveSeedForest.arn_terminals_are_mersenne, `FiveSeedForest.arn_forest_weight_le, `FiveSeedForest.arn_geo_cap, `FiveSeedForest.arn_odd_leaf_series, `FiveSeedForest.arn_deficit, `FiveSeedForest.arn_balance, `FiveSeedForest.arn_upper, `FiveSeedForest.arn_single, `FiveSeedForest.arn_deficit_bound, `FiveSeedForest.arn_no_three, `FiveSeedForest.arn_form, `FiveSeedForest.arn_half, `FiveSeedForest.arn_ratio, `FiveSeedForest.arn_dyadic, `FiveSeedForest.arn_floor, `FiveSeedForest.arn_impossible, `FiveSeedForest.arn_quotient, `FiveSeedForest.arn_mono, `FiveSeedForest.arn_cost_mono, `FiveSeedForest.arn_cap, `FiveSeedForest.arn_no_edge, `FiveSeedForest.arn_disjoint, `FiveSeedForest.arn_sum, `FiveSeedForest.arn_identity, `FiveSeedForest.arn_factor, `FiveSeedForest.arn_div, `FiveSeedForest.arn_restrict, `FiveSeedForest.arn_start, `FiveSeedForest.arn_initial_bound, `FiveSeedForest.arn_clean, `FiveSeedForest.arn_squarefree, `FiveSeedForest.arn_cost_split, `FiveSeedForest.arn_strict, `FiveSeedForest.arn_shift_sub, `FiveSeedForest.arn_shift, `FiveSeedForest.arn_branch, `FiveSeedForest.arn_pos, `FiveSeedForest.arn_cost_div, `FiveSeedForest.arn_power, `FiveSeedForest.arn_transfer, `FiveSeedForest.arn_lift, `FiveSeedForest.arn_descent, `FiveSeedForest.arn_witness, `FiveSeedForest.arn_result, `FiveSeedForest.arn_complete, `FiveSeedForest.arn_beyond] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
