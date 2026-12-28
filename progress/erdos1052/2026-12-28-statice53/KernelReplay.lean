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
  for n in [`FiveSeedForest.stx_ready74, `FiveSeedForest.stx_join, `FiveSeedForest.stx_bin_0, `FiveSeedForest.stx_bin_1, `FiveSeedForest.stx_bin_2, `FiveSeedForest.stx_bin_3, `FiveSeedForest.stx_root, `FiveSeedForest.stx_test74, `FiveSeedForest.stx_pick, `FiveSeedForest.stx_unique74, `FiveSeedForest.stx_exclude74, `FiveSeedForest.stx_small, `FiveSeedForest.stx_first, `FiveSeedForest.stx_size, `FiveSeedForest.stx_prod, `FiveSeedForest.stx_nonzero, `FiveSeedForest.stx_dvd, `FiveSeedForest.stx_rows0, `FiveSeedForest.stx_rows1, `FiveSeedForest.stx_rows2, `FiveSeedForest.stx_rows3, `FiveSeedForest.stx_rows, `FiveSeedForest.stx_table, `FiveSeedForest.stx_repeated, `FiveSeedForest.stx_shift, `FiveSeedForest.stx_key, `FiveSeedForest.stx_sound, `FiveSeedForest.stx_item, `FiveSeedForest.stx_full, `FiveSeedForest.stx_filter, `FiveSeedForest.stx_ready75, `FiveSeedForest.stx_reject, `FiveSeedForest.stx_unique75, `FiveSeedForest.stx_test75, `FiveSeedForest.stx_exclude75, `FiveSeedForest.stx_remaining, `FiveSeedForest.stx_last, `FiveSeedForest.stx_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
