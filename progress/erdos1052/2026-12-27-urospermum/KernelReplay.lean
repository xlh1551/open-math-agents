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
  for n in [`FiveSeedForest.uroPrior_kalmia_minus, `FiveSeedForest.uroPrior_kalmia_neg, `FiveSeedForest.uroPrior_kalmia_mod8, `FiveSeedForest.uroPrior_kalmia_three, `FiveSeedForest.uroPrior_kalmia_match, `FiveSeedForest.uroPrior_kalmia_factor, `FiveSeedForest.uroPrior_lantana_square, `FiveSeedForest.uroPrior_lantana_error, `FiveSeedForest.uroPrior_lantana_transfer, `FiveSeedForest.uroPrior_lantana_high, `FiveSeedForest.uroPrior_lantana_shift, `FiveSeedForest.uroPrior_lantana_pow, `FiveSeedForest.uroPrior_lantana_plus, `FiveSeedForest.uroPrior_lantana_cutoff, `FiveSeedForest.uroPrior_lantana_positive, `FiveSeedForest.uroPrior_lantana_minus, `FiveSeedForest.uroPrior_lantana_negative, `FiveSeedForest.uroPrior_lantana_exclude, `FiveSeedForest.uroPrior_lantana_mod, `FiveSeedForest.uroPrior_lantana_five, `FiveSeedForest.uroPrior_lantana_sign, `FiveSeedForest.uroPrior_lantana_sides, `FiveSeedForest.uroPrior_lantana_shape, `FiveSeedForest.uroPrior_lantana_phase, `FiveSeedForest.uroPrior_lantana_equations, `FiveSeedForest.uroPrior_lantana_tiny, `FiveSeedForest.uroPrior_lantana_both, `FiveSeedForest.uro_room, `FiveSeedForest.uro_no_exact, `FiveSeedForest.uro_sign, `FiveSeedForest.uro_size, `FiveSeedForest.uro_difference, `FiveSeedForest.uro_quotient, `FiveSeedForest.uro_budget_growth, `FiveSeedForest.uro_budget_of_bounds, `FiveSeedForest.uro_standard, `FiveSeedForest.uro_wide, `FiveSeedForest.uro_side, `FiveSeedForest.uro_data, `FiveSeedForest.uro_log_data, `FiveSeedForest.uro_row_card, `FiveSeedForest.uro_subset, `FiveSeedForest.uro_clip, `FiveSeedForest.uro_decode, `FiveSeedForest.uro_rebuild, `FiveSeedForest.uro_fiber, `FiveSeedForest.uro_result, `FiveSeedForest.uro_bounds, `FiveSeedForest.uro_word, `FiveSeedForest.uro_mem, `FiveSeedForest.uro_codes_card, `FiveSeedForest.uro_layer_card, `FiveSeedForest.uro_all_card, `FiveSeedForest.uro_joint_subset, `FiveSeedForest.uro_prior_card, `FiveSeedForest.uro_joint_card, `FiveSeedForest.uro_height, `FiveSeedForest.uro_uniform, `FiveSeedForest.uro_uniform_wide, `FiveSeedForest.uro_standard_rate, `FiveSeedForest.uro_wide_rate, `FiveSeedForest.uro_at_256, `FiveSeedForest.uro_cofactor_49, `FiveSeedForest.uro_product_mod, `FiveSeedForest.uro_shift_row_card, `FiveSeedForest.uro_shift_subset, `FiveSeedForest.uro_shift_layer_card, `FiveSeedForest.uro_shift_card, `FiveSeedForest.uro_shift_mod, `FiveSeedForest.uro_shift_conflict, `FiveSeedForest.uro_shift_match, `FiveSeedForest.uro_shift_five, `FiveSeedForest.uro_shift_phase, `FiveSeedForest.uro_shift_exclude, `FiveSeedForest.uro_shift_power, `FiveSeedForest.uro_shift_split, `FiveSeedForest.uro_shift_sign, `FiveSeedForest.uro_shift_size, `FiveSeedForest.uro_shift_bounds, `FiveSeedForest.uro_shift_data, `FiveSeedForest.uro_shift_result, `FiveSeedForest.uro_shift_word, `FiveSeedForest.uro_shift_mem, `FiveSeedForest.uro_shift_joint_subset, `FiveSeedForest.uro_shift_joint_card, `FiveSeedForest.uro_shift_height, `FiveSeedForest.uro_shift_uniform, `FiveSeedForest.uro_shift_uniform_wide, `FiveSeedForest.uro_shift_r, `FiveSeedForest.uro_shift_small, `FiveSeedForest.uro_shift_prod, `FiveSeedForest.uro_shift_log, `FiveSeedForest.uro_shift_standard_rate, `FiveSeedForest.uro_shift_wide_rate, `FiveSeedForest.uro_shift_range_256, `FiveSeedForest.uro_shift_at_256, `FiveSeedForest.uro_shift_examples] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
