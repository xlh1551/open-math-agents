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
  for n in [`FiveSeedForest.aur_no271, `FiveSeedForest.aur_no1627, `FiveSeedForest.aur_interval, `FiveSeedForest.aur_price, `FiveSeedForest.aur_extract, `FiveSeedForest.aur_power, `FiveSeedForest.aur_member, `FiveSeedForest.aur_start, `FiveSeedForest.aur_initial, `FiveSeedForest.aur_in, `FiveSeedForest.aur_out, `FiveSeedForest.aur_heads, `FiveSeedForest.aur_ratio, `FiveSeedForest.aur_scale, `FiveSeedForest.aur_ceil, `FiveSeedForest.aur_card, `FiveSeedForest.aur_table, `FiveSeedForest.aur_first, `FiveSeedForest.aur_digits, `FiveSeedForest.aur_cast, `FiveSeedForest.aur_test, `FiveSeedForest.aur_eligible, `FiveSeedForest.aur_clear, `FiveSeedForest.aur_keep, `FiveSeedForest.aur_nested, `FiveSeedForest.aur_shell_mem, `FiveSeedForest.aur_shell_coprime, `FiveSeedForest.aur_cut, `FiveSeedForest.aur_reserved, `FiveSeedForest.aur_option, `FiveSeedForest.aur_advance, `FiveSeedForest.aur_large_exception, `FiveSeedForest.aur_multiple, `FiveSeedForest.aur_possible, `FiveSeedForest.aur_four, `FiveSeedForest.aur_cross, `FiveSeedForest.aur_unique, `FiveSeedForest.aur_step, `FiveSeedForest.aur_options, `FiveSeedForest.aur_move, `FiveSeedForest.aur_check2, `FiveSeedForest.aur_check3, `FiveSeedForest.aur_check4, `FiveSeedForest.aur_check5, `FiveSeedForest.aur_check6, `FiveSeedForest.aur_check7, `FiveSeedForest.aur_begin, `FiveSeedForest.aur_next, `FiveSeedForest.aur_five, `FiveSeedForest.aur_seven, `FiveSeedForest.aur_walk, `FiveSeedForest.aur_result, `FiveSeedForest.aur_complete, `FiveSeedForest.aur_beyond, `FiveSeedForest.aur_three, `FiveSeedForest.aur_more] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
