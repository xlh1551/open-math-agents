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
  for n in [`FiveSeedForest.qsn_gap, `FiveSeedForest.qsn_quotient, `FiveSeedForest.qsn_shift, `FiveSeedForest.qsn_square, `FiveSeedForest.qsn_magnitude, `FiveSeedForest.qsn_major, `FiveSeedForest.qsn_size, `FiveSeedForest.qsn_euler, `FiveSeedForest.qsn_partner, `FiveSeedForest.qsn_left, `FiveSeedForest.qsn_right, `FiveSeedForest.qsn_crt, `FiveSeedForest.qsn_linear, `FiveSeedForest.qsn_identity, `FiveSeedForest.qsn_eliminate, `FiveSeedForest.qsn_mem_factors, `FiveSeedForest.qsn_factors_card, `FiveSeedForest.qsn_small_log, `FiveSeedForest.qsn_lower, `FiveSeedForest.qsn_small_index, `FiveSeedForest.qsn_upper, `FiveSeedForest.qsn_above, `FiveSeedForest.qsn_positive, `FiveSeedForest.qsn_bit, `FiveSeedForest.qsn_encode, `FiveSeedForest.qsn_powers, `FiveSeedForest.qsn_witness, `FiveSeedForest.qsn_row_card, `FiveSeedForest.qsn_tail_card, `FiveSeedForest.qsn_mem, `FiveSeedForest.qsn_contains, `FiveSeedForest.qsn_off, `FiveSeedForest.qsn_cover, `FiveSeedForest.qsn_close, `FiveSeedForest.qsn_close_256, `FiveSeedForest.qsn_tail_budget, `FiveSeedForest.qsn_subset, `FiveSeedForest.qsn_joint_card, `FiveSeedForest.qsn_extends, `FiveSeedForest.qsn_height, `FiveSeedForest.qsn_standard_card, `FiveSeedForest.qsn_wide_card, `FiveSeedForest.qsn_standard_rate, `FiveSeedForest.qsn_wide_rate, `FiveSeedForest.qsn_uniform, `FiveSeedForest.qsn_uniform_wide, `FiveSeedForest.qsn_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
