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
  for n in [`FiveSeedForest.llb_size, `FiveSeedForest.llb_unit, `FiveSeedForest.llb_default, `FiveSeedForest.llb_pos, `FiveSeedForest.llb_y_pos, `FiveSeedForest.llb_ret, `FiveSeedForest.llb_boost, `FiveSeedForest.llb_cancel, `FiveSeedForest.llb_inverse, `FiveSeedForest.llb_small, `FiveSeedForest.llb_floor, `FiveSeedForest.llb_drop, `FiveSeedForest.llb_pair_bound, `FiveSeedForest.llb_pair, `FiveSeedForest.llb_complete, `FiveSeedForest.llp_short, `FiveSeedForest.llp_middle, `FiveSeedForest.llp_long, `FiveSeedForest.llp_rows, `FiveSeedForest.llp_test, `FiveSeedForest.llp_rate, `FiveSeedForest.llp_debit, `FiveSeedForest.llp_base_le, `FiveSeedForest.llp_single, `FiveSeedForest.llp_binary, `FiveSeedForest.llp_product, `FiveSeedForest.llp_difference, `FiveSeedForest.llp_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
