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
  for n in [`FiveSeedForest.blb_above, `FiveSeedForest.blb_threshold, `FiveSeedForest.blb_enough, `FiveSeedForest.blb_top, `FiveSeedForest.blb_shift, `FiveSeedForest.blb_extra, `FiveSeedForest.blb_spare, `FiveSeedForest.blb_selected, `FiveSeedForest.blb_high, `FiveSeedForest.blb_union, `FiveSeedForest.blb_interval, `FiveSeedForest.blb_next, `FiveSeedForest.blb_step, `FiveSeedForest.blb_node, `FiveSeedForest.blb_retain, `FiveSeedForest.blb_bound, `FiveSeedForest.blb_a, `FiveSeedForest.blb_b, `FiveSeedForest.blb_first, `FiveSeedForest.blb_second, `FiveSeedForest.blb_route, `FiveSeedForest.blbOrdinaryTest, `FiveSeedForest.blbMajor00, `FiveSeedForest.blbMajor01, `FiveSeedForest.blbMajor02, `FiveSeedForest.blbMajor03, `FiveSeedForest.blbMajor04, `FiveSeedForest.blbMajor05, `FiveSeedForest.blbMajor06, `FiveSeedForest.blbMajor07, `FiveSeedForest.blbMinor00, `FiveSeedForest.blbMinor01, `FiveSeedForest.blbMinor02, `FiveSeedForest.blbMinor03, `FiveSeedForest.blbMinor04, `FiveSeedForest.blbMinor05, `FiveSeedForest.blbMinor06, `FiveSeedForest.blbMinor07, `FiveSeedForest.blbMinor08, `FiveSeedForest.blbMinor09, `FiveSeedForest.blbMinor10, `FiveSeedForest.blbMinor11, `FiveSeedForest.blbMinor12, `FiveSeedForest.blbMinor13, `FiveSeedForest.blbMinor14, `FiveSeedForest.blbMinor15, `FiveSeedForest.blb_cover, `FiveSeedForest.blb_room, `FiveSeedForest.blb_count, `FiveSeedForest.blb_complete, `FiveSeedForest.blb_raise] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
