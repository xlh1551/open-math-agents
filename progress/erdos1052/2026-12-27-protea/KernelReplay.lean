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
  for n in [`FiveSeedForest.prt_signed, `FiveSeedForest.prt_nonzero, `FiveSeedForest.prt_cancel, `FiveSeedForest.prt_eliminate, `FiveSeedForest.prt_gap, `FiveSeedForest.prt_shift, `FiveSeedForest.prt_quotient, `FiveSeedForest.prt_magnitude, `FiveSeedForest.prt_size, `FiveSeedForest.prt_encode, `FiveSeedForest.prt_ct, `FiveSeedForest.prt_witness, `FiveSeedForest.prt_row_card, `FiveSeedForest.prt_tail_card, `FiveSeedForest.prt_mem, `FiveSeedForest.prt_small_log, `FiveSeedForest.prt_contains, `FiveSeedForest.prt_close, `FiveSeedForest.prt_close_256, `FiveSeedForest.prt_prior_card, `FiveSeedForest.prt_linear, `FiveSeedForest.prt_tail_budget, `FiveSeedForest.prt_subset, `FiveSeedForest.prt_joint_card, `FiveSeedForest.prt_extends, `FiveSeedForest.prt_height, `FiveSeedForest.prt_standard_card, `FiveSeedForest.prt_wide_card, `FiveSeedForest.prt_standard_rate, `FiveSeedForest.prt_wide_rate, `FiveSeedForest.prt_uniform, `FiveSeedForest.prt_uniform_wide, `FiveSeedForest.prt_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
