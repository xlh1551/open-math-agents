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
  for n in [`FiveSeedForest.oncPrior_kalmia_small, `FiveSeedForest.oncPrior_myrtle_period, `FiveSeedForest.oncPrior_myrtle_pair, `FiveSeedForest.oncPrior_myrtle_combine, `FiveSeedForest.oncPrior_myrtle_distance, `FiveSeedForest.oncPrior_myrtle_g, `FiveSeedForest.oncPrior_myrtle_product, `FiveSeedForest.oncPrior_myrtle_bounds, `FiveSeedForest.oncPrior_myrtle_upper, `FiveSeedForest.oncPrior_myrtle_mod3, `FiveSeedForest.oncPrior_myrtle_lift, `FiveSeedForest.oncPrior_myrtle_even, `FiveSeedForest.oncPrior_myrtle_lower, `FiveSeedForest.oncPrior_myrtle_size, `FiveSeedForest.oncPrior_myrtle_window, `FiveSeedForest.oncPrior_myrtle_exclude, `FiveSeedForest.oncPrior_myrtle_data, `FiveSeedForest.oncPrior_myrtle_log_bound, `FiveSeedForest.oncPrior_myrtle_log, `FiveSeedForest.oncPrior_orchid_odd, `FiveSeedForest.oncPrior_poppy_member, `FiveSeedForest.oncPrior_poppy_distinct, `FiveSeedForest.oncPrior_poppy_gap, `FiveSeedForest.oncPrior_poppy_shift, `FiveSeedForest.oncPrior_poppy_small, `FiveSeedForest.oncPrior_poppy_close, `FiveSeedForest.oncPrior_poppy_quotient, `FiveSeedForest.oncPrior_poppy_compare, `FiveSeedForest.oncPrior_poppy_cancel, `FiveSeedForest.oncPrior_poppy_ordered, `FiveSeedForest.oncPrior_poppy_unique, `FiveSeedForest.oncPrior_quill_shift, `FiveSeedForest.oncPrior_quill_total, `FiveSeedForest.oncPrior_quill_sample, `FiveSeedForest.oncPrior_quill_samples, `FiveSeedForest.oncPrior_quill_words, `FiveSeedForest.oncPrior_quill_word, `FiveSeedForest.oncPrior_quill_build, `FiveSeedForest.oncPrior_quill_data, `FiveSeedForest.onc_gap, `FiveSeedForest.onc_assign, `FiveSeedForest.onc_injective, `FiveSeedForest.onc_pair_count, `FiveSeedForest.onc_mem, `FiveSeedForest.onc_empty, `FiveSeedForest.onc_count, `FiveSeedForest.onc_card, `FiveSeedForest.onc_scale, `FiveSeedForest.onc_weighted_power, `FiveSeedForest.onc_power, `FiveSeedForest.onc_near_log, `FiveSeedForest.onc_product_log, `FiveSeedForest.onc_lower_log, `FiveSeedForest.onc_bounded, `FiveSeedForest.onc_close, `FiveSeedForest.onc_lower, `FiveSeedForest.onc_subset, `FiveSeedForest.onc_joint_card, `FiveSeedForest.onc_height, `FiveSeedForest.onc_standard_card, `FiveSeedForest.onc_wide_card, `FiveSeedForest.onc_standard_rate, `FiveSeedForest.onc_wide_rate, `FiveSeedForest.onc_uniform, `FiveSeedForest.onc_uniform_wide, `FiveSeedForest.onc_at_256] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
