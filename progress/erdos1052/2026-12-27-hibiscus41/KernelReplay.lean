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
  for n in [`FiveSeedForest.hbs_size, `FiveSeedForest.hbs_prod, `FiveSeedForest.hbs_nonzero, `FiveSeedForest.hbs_dvd, `FiveSeedForest.hbs_rows0, `FiveSeedForest.hbs_rows1, `FiveSeedForest.hbs_rows2, `FiveSeedForest.hbs_rows3, `FiveSeedForest.hbs_rows4, `FiveSeedForest.hbs_rows5, `FiveSeedForest.hbs_rows6, `FiveSeedForest.hbs_rows7, `FiveSeedForest.hbs_rows, `FiveSeedForest.hbs_table, `FiveSeedForest.hbs_repeated, `FiveSeedForest.hbs_shift, `FiveSeedForest.hbs_cover, `FiveSeedForest.hbs_coverage, `FiveSeedForest.hbw_count, `FiveSeedForest.hbw_rate, `FiveSeedForest.hbw_bound, `FiveSeedForest.hbw_unit, `FiveSeedForest.hbw_large, `FiveSeedForest.hbw_rows0, `FiveSeedForest.hbw_rows1, `FiveSeedForest.hbw_rows2, `FiveSeedForest.hbw_rows3, `FiveSeedForest.hbw_rows4, `FiveSeedForest.hbw_rows5, `FiveSeedForest.hbw_rows6, `FiveSeedForest.hbw_rows7, `FiveSeedForest.hbw_rows, `FiveSeedForest.hbw_pair, `FiveSeedForest.hbw_child, `FiveSeedForest.hbw_den, `FiveSeedForest.hbw_low_eq, `FiveSeedForest.hbw_low, `FiveSeedForest.hbw_boost, `FiveSeedForest.hbw_left, `FiveSeedForest.hbw_single, `FiveSeedForest.hbw_step, `FiveSeedForest.hbw_cancel, `FiveSeedForest.hbw_product, `FiveSeedForest.hbw_delete, `FiveSeedForest.hbw_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
