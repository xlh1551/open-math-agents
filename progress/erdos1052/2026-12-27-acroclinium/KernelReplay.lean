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
  for n in [`FiveSeedForest.acr_t, `FiveSeedForest.acr_scale, `FiveSeedForest.acr_div, `FiveSeedForest.acr_growth, `FiveSeedForest.acr_witness, `FiveSeedForest.acr_factor, `FiveSeedForest.acr_limit, `FiveSeedForest.acr_room, `FiveSeedForest.acr_seq_base, `FiveSeedForest.acr_zero_form, `FiveSeedForest.acr_even_seq, `FiveSeedForest.acr_difference, `FiveSeedForest.acr_power_difference, `FiveSeedForest.acr_lower_form, `FiveSeedForest.acr_seq_mono, `FiveSeedForest.acr_upper_one, `FiveSeedForest.acr_one_value, `FiveSeedForest.acr_one_low, `FiveSeedForest.acr_one_high, `FiveSeedForest.acr_shift, `FiveSeedForest.acr_left, `FiveSeedForest.acr_right, `FiveSeedForest.acr_signed, `FiveSeedForest.acr_poly, `FiveSeedForest.acr_eliminate, `FiveSeedForest.acr_record, `FiveSeedForest.acr_mag, `FiveSeedForest.acr_coeff, `FiveSeedForest.acr_high, `FiveSeedForest.acr_upper_shift, `FiveSeedForest.acr_upper_form, `FiveSeedForest.acr_upper_large, `FiveSeedForest.acr_nonzero, `FiveSeedForest.acr_bound, `FiveSeedForest.acr_no_bad, `FiveSeedForest.acr_point, `FiveSeedForest.acr_bits, `FiveSeedForest.acr_window, `FiveSeedForest.acr_three, `FiveSeedForest.acr_five, `FiveSeedForest.acr_examples, `FiveSeedForest.acr_widths] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
