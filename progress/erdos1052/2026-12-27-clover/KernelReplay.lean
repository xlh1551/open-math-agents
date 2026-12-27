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
  for n in [`FiveSeedForest.clv_sift, `FiveSeedForest.clv_even, `FiveSeedForest.clv_harmonic, `FiveSeedForest.clv_ledger, `FiveSeedForest.clv_support41, `FiveSeedForest.clv_rows41, `FiveSeedForest.clv_order41, `FiveSeedForest.clv_sum41, `FiveSeedForest.clv_excess41, `FiveSeedForest.clv_support53, `FiveSeedForest.clv_rows53, `FiveSeedForest.clv_order53, `FiveSeedForest.clv_sum53, `FiveSeedForest.clv_excess53, `FiveSeedForest.clv_excess, `FiveSeedForest.clv_small, `FiveSeedForest.clv_remainder, `FiveSeedForest.clv_tail, `FiveSeedForest.clv_y, `FiveSeedForest.clv_prod, `FiveSeedForest.clv_z_gt, `FiveSeedForest.clv_table, `FiveSeedForest.clv_floor, `FiveSeedForest.clv_ratio, `FiveSeedForest.clv_full, `FiveSeedForest.clv_split, `FiveSeedForest.clv_repeated, `FiveSeedForest.clv_upper, `FiveSeedForest.clv_first, `FiveSeedForest.clv_shifts, `FiveSeedForest.clv_eleven, `FiveSeedForest.clv_pair, `FiveSeedForest.clv_closed, `FiveSeedForest.clv_skip, `FiveSeedForest.clv_once, `FiveSeedForest.clv_limit, `FiveSeedForest.clv_credit, `FiveSeedForest.clv_high, `FiveSeedForest.clv_low, `FiveSeedForest.clv_bound, `FiveSeedForest.clv_more, `FiveSeedForest.clv_positive, `FiveSeedForest.clv_boost, `FiveSeedForest.clv_step, `FiveSeedForest.clv_exchange, `FiveSeedForest.clv_weight, `FiveSeedForest.clv_parent, `FiveSeedForest.clv_forced, `FiveSeedForest.clv_17, `FiveSeedForest.clv_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
