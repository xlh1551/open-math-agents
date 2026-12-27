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
  for n in [`FiveSeedForest.cin_cap, `FiveSeedForest.cin_root, `FiveSeedForest.cin_reserve, `FiveSeedForest.cin_mem, `FiveSeedForest.cin_disjoint, `FiveSeedForest.cin_parent, `FiveSeedForest.cin_sub, `FiveSeedForest.cin_closed, `FiveSeedForest.cin_seven, `FiveSeedForest.cin_shift, `FiveSeedForest.cin_extra, `FiveSeedForest.cin_budget, `FiveSeedForest.cin_gain, `FiveSeedForest.cin_balance, `FiveSeedForest.cin_outside, `FiveSeedForest.cin_identity, `FiveSeedForest.cin_upper_gain, `FiveSeedForest.cin_height, `FiveSeedForest.cin_four, `FiveSeedForest.cin_repeated, `FiveSeedForest.cin_upper, `FiveSeedForest.cin_nonneg, `FiveSeedForest.cin_far, `FiveSeedForest.cin_pair, `FiveSeedForest.cin_tail, `FiveSeedForest.cin_pos, `FiveSeedForest.cin_le, `FiveSeedForest.cin_credit, `FiveSeedForest.cin_compare, `FiveSeedForest.cin_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
