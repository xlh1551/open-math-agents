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
  for n in [`FiveSeedForest.aub_spec, `FiveSeedForest.aub_pay, `FiveSeedForest.aub_unique, `FiveSeedForest.aub_unused, `FiveSeedForest.aub_child, `FiveSeedForest.aub_nonneg, `FiveSeedForest.aub_boost, `FiveSeedForest.aub_step, `FiveSeedForest.aub_weight, `FiveSeedForest.aub_deficit, `FiveSeedForest.aub_form, `FiveSeedForest.aub_series, `FiveSeedForest.aub_bare, `FiveSeedForest.aub_paid_count, `FiveSeedForest.aub_inject, `FiveSeedForest.aub_count, `FiveSeedForest.aub_tail, `FiveSeedForest.aub_small, `FiveSeedForest.aub_floor, `FiveSeedForest.aub_bound, `FiveSeedForest.aub_coprime, `FiveSeedForest.aub_cap, `FiveSeedForest.aub_paid_size, `FiveSeedForest.aub_bare_product, `FiveSeedForest.aub_paid_product, `FiveSeedForest.aub_product, `FiveSeedForest.aub_split_pay, `FiveSeedForest.aub_range, `FiveSeedForest.aub_exact, `FiveSeedForest.aub_interval, `FiveSeedForest.aub_shorten, `FiveSeedForest.aub_capacity, `FiveSeedForest.aub_power, `FiveSeedForest.aub_ceiling, `FiveSeedForest.aub_exponents, `FiveSeedForest.aub_scale, `FiveSeedForest.aub_window, `FiveSeedForest.aub_pair, `FiveSeedForest.aub_root, `FiveSeedForest.aub_cancel, `FiveSeedForest.aub_paid, `FiveSeedForest.aub_two, `FiveSeedForest.aub_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
