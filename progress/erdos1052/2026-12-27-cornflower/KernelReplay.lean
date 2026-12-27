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
  for n in [`FiveSeedForest.cft_cons, `FiveSeedForest.cft_bounds, `FiveSeedForest.cft_le, `FiveSeedForest.cft_zero, `FiveSeedForest.cft_pos, `FiveSeedForest.cft_anti, `FiveSeedForest.cft_next, `FiveSeedForest.cft_skip, `FiveSeedForest.cft_product, `FiveSeedForest.cfl_right, `FiveSeedForest.cfl_paid_disjoint, `FiveSeedForest.cfl_free_disjoint, `FiveSeedForest.cfl_form, `FiveSeedForest.cfl_miss, `FiveSeedForest.cfl_large, `FiveSeedForest.cfl_transfer, `FiveSeedForest.cfl_union, `FiveSeedForest.cfl_floor_pos, `FiveSeedForest.cfl_deficit, `FiveSeedForest.cfl_tail, `FiveSeedForest.cfl_remove, `FiveSeedForest.cfl_free, `FiveSeedForest.cfl_nonneg, `FiveSeedForest.cfl_cost_pos, `FiveSeedForest.cfl_split, `FiveSeedForest.cfl_complete, `FiveSeedForest.cfy_unit, `FiveSeedForest.cfy_default, `FiveSeedForest.cfy_base_pos, `FiveSeedForest.cfy_prod, `FiveSeedForest.cfy_baseline, `FiveSeedForest.cfy_test, `FiveSeedForest.cfy_paid, `FiveSeedForest.cfz_table, `FiveSeedForest.cfz_tail, `FiveSeedForest.cfz_check, `FiveSeedForest.cfz_nonneg, `FiveSeedForest.cfz_one, `FiveSeedForest.cfz_binary, `FiveSeedForest.cfz_outside, `FiveSeedForest.cfz_entry, `FiveSeedForest.cfz_pos, `FiveSeedForest.cfz_anti, `FiveSeedForest.cfz_product, `FiveSeedForest.cfz_group, `FiveSeedForest.cfz_exchange, `FiveSeedForest.cfz_repeat, `FiveSeedForest.cfz_overlap, `FiveSeedForest.cfz_paid, `FiveSeedForest.cfz_baseline, `FiveSeedForest.cfz_cost, `FiveSeedForest.cfz_complete, `FiveSeedForest.cfv_expand, `FiveSeedForest.cfv_check, `FiveSeedForest.cfv_exclude, `FiveSeedForest.cfv_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
