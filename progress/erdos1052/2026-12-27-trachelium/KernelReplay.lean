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
  for n in [`FiveSeedForest.tcl_slack, `FiveSeedForest.tcl_index, `FiveSeedForest.tcl_cancel, `FiveSeedForest.tcl_affine, `FiveSeedForest.tcl_fiber_card, `FiveSeedForest.tcl_fiber_mem, `FiveSeedForest.tcl_row_card, `FiveSeedForest.tcl_band_card, `FiveSeedForest.tcl_tail_card, `FiveSeedForest.tcl_all_card, `FiveSeedForest.tcl_size, `FiveSeedForest.tcl_size_power, `FiveSeedForest.tcl_base, `FiveSeedForest.tcl_pos_budget, `FiveSeedForest.tcl_zero_budget, `FiveSeedForest.tcl_standard, `FiveSeedForest.tcl_wide, `FiveSeedForest.tcl_zeros_subset, `FiveSeedForest.tcl_zeros_sharp, `FiveSeedForest.tcl_zeros_card, `FiveSeedForest.tcl_word, `FiveSeedForest.tcl_finish, `FiveSeedForest.tcl_linear, `FiveSeedForest.tcl_lower, `FiveSeedForest.tcl_zero, `FiveSeedForest.tcl_mem, `FiveSeedForest.tcl_subset, `FiveSeedForest.tcl_joint_card, `FiveSeedForest.tcl_extends, `FiveSeedForest.tcl_all_range, `FiveSeedForest.tcl_family, `FiveSeedForest.tcl_height, `FiveSeedForest.tcl_uniform, `FiveSeedForest.tcl_uniform_wide, `FiveSeedForest.tcl_standard_rate, `FiveSeedForest.tcl_wide_rate, `FiveSeedForest.tcl_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
