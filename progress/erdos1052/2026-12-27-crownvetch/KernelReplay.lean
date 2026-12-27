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
  for n in [`FiveSeedForest.cto_list, `FiveSeedForest.cto_smooth, `FiveSeedForest.cto_cover, `FiveSeedForest.cto_hit, `FiveSeedForest.cto_right, `FiveSeedForest.cto_paid_disjoint, `FiveSeedForest.cto_free_disjoint, `FiveSeedForest.cto_form, `FiveSeedForest.cto_miss, `FiveSeedForest.cto_large, `FiveSeedForest.cto_outside, `FiveSeedForest.cto_transfer, `FiveSeedForest.cto_bonus, `FiveSeedForest.cto_floor_pos, `FiveSeedForest.cto_deficit, `FiveSeedForest.cto_tail, `FiveSeedForest.cto_remove, `FiveSeedForest.cto_free, `FiveSeedForest.cto_binary, `FiveSeedForest.cto_union, `FiveSeedForest.cto_plain, `FiveSeedForest.cto_complete, `FiveSeedForest.cwl_unit, `FiveSeedForest.cwl_default, `FiveSeedForest.cwl_base_pos, `FiveSeedForest.cwl_prod, `FiveSeedForest.cwl_baseline, `FiveSeedForest.cwl_test, `FiveSeedForest.cwl_paid, `FiveSeedForest.cwl_unique, `FiveSeedForest.cwl_hits, `FiveSeedForest.cwl_inj, `FiveSeedForest.cwl_flags, `FiveSeedForest.cwl_skip, `FiveSeedForest.cwl_hit, `FiveSeedForest.cwl_small, `FiveSeedForest.cwl_far, `FiveSeedForest.cwl_surrogate, `FiveSeedForest.cwl_pos, `FiveSeedForest.cwl_a_pos, `FiveSeedForest.cwl_left, `FiveSeedForest.cwl_binary, `FiveSeedForest.cwl_outside, `FiveSeedForest.cwl_joint, `FiveSeedForest.cwl_cost, `FiveSeedForest.cwl_flag, `FiveSeedForest.cwl_nonneg, `FiveSeedForest.cwl_y, `FiveSeedForest.cwl_r, `FiveSeedForest.cwl_complete, `FiveSeedForest.cru_table, `FiveSeedForest.cru_tail, `FiveSeedForest.cru_check, `FiveSeedForest.crc_three, `FiveSeedForest.crc_same, `FiveSeedForest.crc_power, `FiveSeedForest.crc_has, `FiveSeedForest.crc_count, `FiveSeedForest.crc_inj, `FiveSeedForest.crc_card, `FiveSeedForest.crc_group, `FiveSeedForest.crc_pos, `FiveSeedForest.crc_unit, `FiveSeedForest.crc_one, `FiveSeedForest.crc_late, `FiveSeedForest.crc_entry, `FiveSeedForest.crc_weight, `FiveSeedForest.crc_full, `FiveSeedForest.crc_flag, `FiveSeedForest.crc_debit, `FiveSeedForest.crc_rest, `FiveSeedForest.crc_first, `FiveSeedForest.crc_complete, `FiveSeedForest.crw_equal, `FiveSeedForest.crw_congr, `FiveSeedForest.crw_check, `FiveSeedForest.crw_exclude, `FiveSeedForest.crw_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
