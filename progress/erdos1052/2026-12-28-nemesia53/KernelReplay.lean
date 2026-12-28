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
  for n in [`FiveSeedForest.nmx_tail, `FiveSeedForest.nmx_nil, `FiveSeedForest.nmx_head, `FiveSeedForest.nmx_part, `FiveSeedForest.nmx_val, `FiveSeedForest.nmx_le, `FiveSeedForest.nmx_base, `FiveSeedForest.nmx_step, `FiveSeedForest.nmx_bound, `FiveSeedForest.nmx_low_01, `FiveSeedForest.nmx_low_02, `FiveSeedForest.nmx_low_03, `FiveSeedForest.nmx_low_04, `FiveSeedForest.nmx_low_05, `FiveSeedForest.nmx_low_06, `FiveSeedForest.nmx_low_07, `FiveSeedForest.nmx_low_08, `FiveSeedForest.nmx_low_09, `FiveSeedForest.nmx_low_10, `FiveSeedForest.nmx_low_11, `FiveSeedForest.nmx_all_low, `FiveSeedForest.nmx_high_01, `FiveSeedForest.nmx_high_02, `FiveSeedForest.nmx_high_03, `FiveSeedForest.nmx_high_04, `FiveSeedForest.nmx_high_05, `FiveSeedForest.nmx_high_06, `FiveSeedForest.nmx_high_07, `FiveSeedForest.nmx_high_08, `FiveSeedForest.nmx_high_09, `FiveSeedForest.nmx_high_10, `FiveSeedForest.nmx_high_11, `FiveSeedForest.nmx_all_high, `FiveSeedForest.nmx_catalogues, `FiveSeedForest.nmx_target, `FiveSeedForest.nmx_update, `FiveSeedForest.nmx_delta, `FiveSeedForest.nmx_strict, `FiveSeedForest.nmx_small, `FiveSeedForest.nmx_cut, `FiveSeedForest.nmx_complete, `FiveSeedForest.nmx_root] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
