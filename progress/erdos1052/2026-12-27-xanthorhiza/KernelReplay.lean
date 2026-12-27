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
  for n in [`FiveSeedForest.xrh_irow_card, `FiveSeedForest.xrh_isubset, `FiveSeedForest.xrh_frow_card, `FiveSeedForest.xrh_fsubset, `FiveSeedForest.xrh_phase, `FiveSeedForest.xrh_mod, `FiveSeedForest.xrh_eight, `FiveSeedForest.xrh_budget_growth, `FiveSeedForest.xrh_budget_of_bounds, `FiveSeedForest.xrh_standard, `FiveSeedForest.xrh_wide, `FiveSeedForest.xrh_upper, `FiveSeedForest.xrh_sum, `FiveSeedForest.xrh_exclude, `FiveSeedForest.xrh_clip, `FiveSeedForest.xrh_rebuild, `FiveSeedForest.xrh_ilayer_card, `FiveSeedForest.xrh_flayer_card, `FiveSeedForest.xrh_iall_card, `FiveSeedForest.xrh_fall_card, `FiveSeedForest.xrh_joint_subset, `FiveSeedForest.xrh_joint_card, `FiveSeedForest.xrh_record, `FiveSeedForest.xrh_iword, `FiveSeedForest.xrh_fword, `FiveSeedForest.xrh_relation, `FiveSeedForest.xrh_sign, `FiveSeedForest.xrh_negative, `FiveSeedForest.xrh_positive, `FiveSeedForest.xrh_weak, `FiveSeedForest.xrh_data_negative, `FiveSeedForest.xrh_data_positive, `FiveSeedForest.xrh_point_examples, `FiveSeedForest.xrh_ismall, `FiveSeedForest.xrh_log, `FiveSeedForest.xrh_mem, `FiveSeedForest.xrh_height, `FiveSeedForest.xrh_uniform, `FiveSeedForest.xrh_uniform_wide, `FiveSeedForest.xrh_standard_rate, `FiveSeedForest.xrh_wide_rate, `FiveSeedForest.xrh_full, `FiveSeedForest.xrh_window, `FiveSeedForest.xrh_at_256, `FiveSeedForest.xrh_examples] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
