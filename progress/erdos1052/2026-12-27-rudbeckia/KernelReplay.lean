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
  for n in [`FiveSeedForest.rdk_not_three, `FiveSeedForest.rdk_clear, `FiveSeedForest.rdk_left, `FiveSeedForest.rdk_right, `FiveSeedForest.rdk_linear, `FiveSeedForest.rdk_identity, `FiveSeedForest.rdk_eliminate, `FiveSeedForest.rdk_upper_side, `FiveSeedForest.rdk_endpoint, `FiveSeedForest.rdk_quotient, `FiveSeedForest.rdk_scale, `FiveSeedForest.rdk_magnitude, `FiveSeedForest.rdk_major, `FiveSeedForest.rdk_size, `FiveSeedForest.rdk_lower_residue, `FiveSeedForest.rdk_lower, `FiveSeedForest.rdk_index, `FiveSeedForest.rdk_at_one, `FiveSeedForest.rdk_upper, `FiveSeedForest.rdk_above, `FiveSeedForest.rdk_positive, `FiveSeedForest.rdk_encode, `FiveSeedForest.rdk_witness, `FiveSeedForest.rdk_row_card, `FiveSeedForest.rdk_tail_card, `FiveSeedForest.rdk_mem, `FiveSeedForest.rdk_small_log, `FiveSeedForest.rdk_contains, `FiveSeedForest.rdk_below, `FiveSeedForest.rdk_cover, `FiveSeedForest.rdk_close_sharp, `FiveSeedForest.rdk_close, `FiveSeedForest.rdk_close_256, `FiveSeedForest.rdk_tail_budget, `FiveSeedForest.rdk_subset, `FiveSeedForest.rdk_prior_card, `FiveSeedForest.rdk_joint_card, `FiveSeedForest.rdk_extends, `FiveSeedForest.rdk_height, `FiveSeedForest.rdk_standard_card, `FiveSeedForest.rdk_wide_card, `FiveSeedForest.rdk_standard_rate, `FiveSeedForest.rdk_wide_rate, `FiveSeedForest.rdk_uniform, `FiveSeedForest.rdk_uniform_wide, `FiveSeedForest.rdk_full_close_256, `FiveSeedForest.rdk_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
