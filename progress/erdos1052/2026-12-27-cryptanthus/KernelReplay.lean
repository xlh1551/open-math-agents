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
  for n in [`FiveSeedForest.cyp_window, `FiveSeedForest.cyp_root, `FiveSeedForest.cyp_select, `FiveSeedForest.cyp_drop, `FiveSeedForest.cyp_closed, `FiveSeedForest.cyp_complement, `FiveSeedForest.cyp_budget, `FiveSeedForest.cyp_nonneg, `FiveSeedForest.cyp_far, `FiveSeedForest.cyp_pair, `FiveSeedForest.cyp_tail, `FiveSeedForest.cyp_dyadic, `FiveSeedForest.cyp_binary, `FiveSeedForest.cyp_upper, `FiveSeedForest.cyp_compare, `FiveSeedForest.cyp_complete, `FiveSeedForest.cyp_right, `FiveSeedForest.cyp_form, `FiveSeedForest.cyp_large, `FiveSeedForest.cyp_outside, `FiveSeedForest.cyp_free_tail, `FiveSeedForest.cyp_remove, `FiveSeedForest.cyp_free, `FiveSeedForest.cyp_binary_free, `FiveSeedForest.cyp_small, `FiveSeedForest.cyp_factors, `FiveSeedForest.cyp_split_free, `FiveSeedForest.cyp_paid_outside, `FiveSeedForest.cyp_joint, `FiveSeedForest.cyp_cost, `FiveSeedForest.cyp_fixed_nonneg, `FiveSeedForest.cyp_basic, `FiveSeedForest.cyp_inj, `FiveSeedForest.cyp_count, `FiveSeedForest.cyp_a, `FiveSeedForest.cyp_flag, `FiveSeedForest.cyp_r, `FiveSeedForest.cyp_binary_y, `FiveSeedForest.cyp_y, `FiveSeedForest.cyp_good, `FiveSeedForest.cyp_price, `FiveSeedForest.cyp_decode, `FiveSeedForest.cyp_codes, `FiveSeedForest.cyp_group, `FiveSeedForest.cyp_entry, `FiveSeedForest.cyp_weight, `FiveSeedForest.cyp_rest, `FiveSeedForest.cyp_paid, `FiveSeedForest.cyp_initial, `FiveSeedForest.cyp_tests] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
