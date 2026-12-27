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
  for n in [`FiveSeedForest.cmf_right, `FiveSeedForest.cmf_paid_disjoint, `FiveSeedForest.cmf_free_disjoint, `FiveSeedForest.cmf_form, `FiveSeedForest.cmf_miss, `FiveSeedForest.cmf_large, `FiveSeedForest.cmf_transfer, `FiveSeedForest.cmf_union, `FiveSeedForest.cmf_floor_pos, `FiveSeedForest.cmf_deficit, `FiveSeedForest.cmf_tail, `FiveSeedForest.cmf_remove, `FiveSeedForest.cmf_free, `FiveSeedForest.cmf_nonneg, `FiveSeedForest.cmf_cost_pos, `FiveSeedForest.cmf_split, `FiveSeedForest.cmf_complete, `FiveSeedForest.cmy_unit, `FiveSeedForest.cmy_default, `FiveSeedForest.cmy_base_pos, `FiveSeedForest.cmy_prod, `FiveSeedForest.cmy_baseline, `FiveSeedForest.cmy_test, `FiveSeedForest.cmy_paid, `FiveSeedForest.cmz_table, `FiveSeedForest.cmz_pos, `FiveSeedForest.cmz_anti, `FiveSeedForest.cmz_check, `FiveSeedForest.cmz_nonneg, `FiveSeedForest.cmz_one, `FiveSeedForest.cmz_binary, `FiveSeedForest.cmz_outside, `FiveSeedForest.cmz_entry, `FiveSeedForest.cmz_later, `FiveSeedForest.cmz_first, `FiveSeedForest.cmz_uniform, `FiveSeedForest.cmz_product, `FiveSeedForest.cmz_group, `FiveSeedForest.cmz_exchange, `FiveSeedForest.cmz_repeat, `FiveSeedForest.cmz_overlap, `FiveSeedForest.cmz_paid, `FiveSeedForest.cmz_baseline, `FiveSeedForest.cmz_cost, `FiveSeedForest.cmz_complete, `FiveSeedForest.cmv_mem, `FiveSeedForest.cmv_expand, `FiveSeedForest.cmv_check, `FiveSeedForest.cmv_exclude, `FiveSeedForest.cmv_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
