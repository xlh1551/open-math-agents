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
  for n in [`FiveSeedForest.abt_norm, `FiveSeedForest.abt_vanish, `FiveSeedForest.abt_scale, `FiveSeedForest.abt_div, `FiveSeedForest.abt_growth, `FiveSeedForest.abt_seq_bits, `FiveSeedForest.abt_zero_even, `FiveSeedForest.abt_common, `FiveSeedForest.abt_descend, `FiveSeedForest.abt_zero_lift, `FiveSeedForest.abt_witness, `FiveSeedForest.abt_factor, `FiveSeedForest.abt_limit, `FiveSeedForest.abt_identity, `FiveSeedForest.abt_zero_mod, `FiveSeedForest.abt_force, `FiveSeedForest.abt_magnitude, `FiveSeedForest.abt_coeff, `FiveSeedForest.abt_high, `FiveSeedForest.abt_shift, `FiveSeedForest.abt_square, `FiveSeedForest.abt_left, `FiveSeedForest.abt_right, `FiveSeedForest.abt_signed, `FiveSeedForest.abt_poly, `FiveSeedForest.abt_eliminate, `FiveSeedForest.abt_record, `FiveSeedForest.abt_ratio_square, `FiveSeedForest.abt_q_bound, `FiveSeedForest.abt_z_bound, `FiveSeedForest.abt_estimate, `FiveSeedForest.abt_seq_tight, `FiveSeedForest.abt_dominance, `FiveSeedForest.abt_nonzero, `FiveSeedForest.abt_room, `FiveSeedForest.abt_bound, `FiveSeedForest.abt_no_bad, `FiveSeedForest.abt_point, `FiveSeedForest.abt_bits, `FiveSeedForest.abt_five, `FiveSeedForest.abt_five_point, `FiveSeedForest.abt_at_617] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
