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
  for n in [`FiveSeedForest.sld_small, `FiveSeedForest.sld_magnitude, `FiveSeedForest.sld_induct, `FiveSeedForest.sld_seq_step, `FiveSeedForest.sld_seq_bound, `FiveSeedForest.sld_growth, `FiveSeedForest.sld_power, `FiveSeedForest.sld_even_power, `FiveSeedForest.sld_left, `FiveSeedForest.sld_right, `FiveSeedForest.sld_signed, `FiveSeedForest.sld_coeff, `FiveSeedForest.sld_size, `FiveSeedForest.sld_seq_cast, `FiveSeedForest.sld_norm, `FiveSeedForest.sld_vanish, `FiveSeedForest.sld_poly, `FiveSeedForest.sld_eliminate, `FiveSeedForest.sld_lower, `FiveSeedForest.sld_upper_le, `FiveSeedForest.sld_seq_nonneg, `FiveSeedForest.sld_upper, `FiveSeedForest.sld_positive, `FiveSeedForest.sld_mem_factors, `FiveSeedForest.sld_factors_card, `FiveSeedForest.sld_small_log, `FiveSeedForest.sld_encode, `FiveSeedForest.sld_span, `FiveSeedForest.sld_witness, `FiveSeedForest.sld_row_card, `FiveSeedForest.sld_tail_card, `FiveSeedForest.sld_mem, `FiveSeedForest.sld_family, `FiveSeedForest.sld_fixed, `FiveSeedForest.sld_many_card, `FiveSeedForest.sld_many, `FiveSeedForest.sld_contains, `FiveSeedForest.sld_cover, `FiveSeedForest.sld_close_sharp, `FiveSeedForest.sld_close, `FiveSeedForest.sld_close_256, `FiveSeedForest.sld_tail_budget, `FiveSeedForest.sld_subset, `FiveSeedForest.sld_joint_card, `FiveSeedForest.sld_extends, `FiveSeedForest.sld_height, `FiveSeedForest.sld_standard_card, `FiveSeedForest.sld_wide_card, `FiveSeedForest.sld_standard_rate, `FiveSeedForest.sld_wide_rate, `FiveSeedForest.sld_uniform, `FiveSeedForest.sld_uniform_wide, `FiveSeedForest.sld_in_many, `FiveSeedForest.sld_full_close_256, `FiveSeedForest.sld_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
