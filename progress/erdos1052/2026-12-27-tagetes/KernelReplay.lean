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
  for n in [`FiveSeedForest.tgt_norm, `FiveSeedForest.tgt_abs, `FiveSeedForest.tgt_seq_product, `FiveSeedForest.tgt_seq_double, `FiveSeedForest.tgt_form_double, `FiveSeedForest.tgt_form_factor, `FiveSeedForest.tgt_left, `FiveSeedForest.tgt_right, `FiveSeedForest.tgt_sign_bit, `FiveSeedForest.tgt_seq_increase, `FiveSeedForest.tgt_seq_nz, `FiveSeedForest.tgt_even_exponent, `FiveSeedForest.tgt_halve, `FiveSeedForest.tgt_eighth, `FiveSeedForest.tgt_eight, `FiveSeedForest.tgt_sixteen, `FiveSeedForest.tgt_twentyfour, `FiveSeedForest.tgt_odd_j, `FiveSeedForest.tgt_lower, `FiveSeedForest.tgt_poly, `FiveSeedForest.tgt_eliminate, `FiveSeedForest.tgt_magnitude, `FiveSeedForest.tgt_upper_le, `FiveSeedForest.tgt_seq_le, `FiveSeedForest.tgt_upper, `FiveSeedForest.tgt_positive, `FiveSeedForest.tgt_limit_le, `FiveSeedForest.tgt_short, `FiveSeedForest.tgt_growth, `FiveSeedForest.tgt_coeff, `FiveSeedForest.tgt_size, `FiveSeedForest.tgt_encode, `FiveSeedForest.tgt_span, `FiveSeedForest.tgt_witness, `FiveSeedForest.tgt_row_card, `FiveSeedForest.tgt_tail_sharp, `FiveSeedForest.tgt_tail_card, `FiveSeedForest.tgt_mem, `FiveSeedForest.tgt_family, `FiveSeedForest.tgt_fixed, `FiveSeedForest.tgt_many_sharp, `FiveSeedForest.tgt_many_card, `FiveSeedForest.tgt_many_short, `FiveSeedForest.tgt_many, `FiveSeedForest.tgt_contains, `FiveSeedForest.tgt_cover, `FiveSeedForest.tgt_close_sharp, `FiveSeedForest.tgt_close, `FiveSeedForest.tgt_close_256, `FiveSeedForest.tgt_tail_budget, `FiveSeedForest.tgt_subset, `FiveSeedForest.tgt_joint_card, `FiveSeedForest.tgt_extends, `FiveSeedForest.tgt_height, `FiveSeedForest.tgt_standard_card, `FiveSeedForest.tgt_wide_card, `FiveSeedForest.tgt_standard_rate, `FiveSeedForest.tgt_wide_rate, `FiveSeedForest.tgt_uniform, `FiveSeedForest.tgt_uniform_wide, `FiveSeedForest.tgt_split, `FiveSeedForest.tgt_all_close, `FiveSeedForest.tgt_all_range, `FiveSeedForest.tgt_all_256, `FiveSeedForest.tgt_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
