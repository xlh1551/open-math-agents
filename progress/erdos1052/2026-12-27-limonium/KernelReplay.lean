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
  for n in [`FiveSeedForest.lmn_words_card, `FiveSeedForest.lmn_zero, `FiveSeedForest.lmn_short, `FiveSeedForest.lmn_suffix, `FiveSeedForest.lmn_half, `FiveSeedForest.lmn_word, `FiveSeedForest.lmn_odd_card, `FiveSeedForest.lmn_parity, `FiveSeedForest.lmn_raw_card, `FiveSeedForest.lmn_fiber_card, `FiveSeedForest.lmn_tiny_size, `FiveSeedForest.lmn_tiny_sharp, `FiveSeedForest.lmn_tiny_card, `FiveSeedForest.lmn_budget, `FiveSeedForest.lmn_lower_sign, `FiveSeedForest.lmn_lower, `FiveSeedForest.lmn_count, `FiveSeedForest.lmn_decay, `FiveSeedForest.lmn_upper_sign, `FiveSeedForest.lmn_upper, `FiveSeedForest.lmn_row_card, `FiveSeedForest.lmn_level_card, `FiveSeedForest.lmn_level_empty, `FiveSeedForest.lmn_level_mem, `FiveSeedForest.lmn_level_bound, `FiveSeedForest.lmn_tail_mem, `FiveSeedForest.lmn_tail_card, `FiveSeedForest.lmn_exceptions_card, `FiveSeedForest.lmn_odd_size, `FiveSeedForest.lmn_odd_iff, `FiveSeedForest.lmn_good_iff, `FiveSeedForest.lmn_density, `FiveSeedForest.lmn_cap, `FiveSeedForest.lmn_row_failure, `FiveSeedForest.lmn_failure, `FiveSeedForest.lmn_tail_height, `FiveSeedForest.lmn_height, `FiveSeedForest.lmn_uniform] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
