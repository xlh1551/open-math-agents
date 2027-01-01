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
  for n in [`FiveSeedForest.bst_counts, `FiveSeedForest.bst_shift, `FiveSeedForest.bst_extra, `FiveSeedForest.bst_spare, `FiveSeedForest.bst_union, `FiveSeedForest.bst_count, `FiveSeedForest.bst_divisors, `FiveSeedForest.bst_row, `FiveSeedForest.bst_product, `FiveSeedForest.bst_factor, `FiveSeedForest.bst_odd, `FiveSeedForest.bst_qualify, `FiveSeedForest.bst_bits, `FiveSeedForest.bst_range, `FiveSeedForest.bst_mixed, `FiveSeedForest.bst_mass, `FiveSeedForest.bst_pair, `FiveSeedForest.bst_support, `FiveSeedForest.bst_divisor, `FiveSeedForest.bst_cover, `FiveSeedForest.bst_bound, `FiveSeedForest.bst_check, `FiveSeedForest.bst_survives, `FiveSeedForest.bstPart1Base11From12Slice0, `FiveSeedForest.bstPart1Base11From12Slice1, `FiveSeedForest.bstPart1Base11From12Slice2, `FiveSeedForest.bstPart1Base11From12Slice3, `FiveSeedForest.bstPart1Base11From12Slice4, `FiveSeedForest.bstPart1Base11From12Slice5, `FiveSeedForest.bstPart1Base11From12Slice6, `FiveSeedForest.bstPart1Base11From12Slice7, `FiveSeedForest.bstPart1Base11From12Slice8, `FiveSeedForest.bstPart1Base11From12Slice9, `FiveSeedForest.bstPart1Base11From12, `FiveSeedForest.bstPart1Base17From09Slice0, `FiveSeedForest.bstPart1Base17From09Slice1, `FiveSeedForest.bstPart1Base17From09Slice2, `FiveSeedForest.bstPart1Base17From09Slice3, `FiveSeedForest.bstPart1Base17From09Slice4, `FiveSeedForest.bstPart1Base17From09Slice5, `FiveSeedForest.bstPart1Base17From09, `FiveSeedForest.bstPart1Base17From10Slice0, `FiveSeedForest.bstPart1Base17From10Slice1, `FiveSeedForest.bstPart1Base17From10Slice2, `FiveSeedForest.bstPart1Base17From10Slice3, `FiveSeedForest.bstPart1Base17From10Slice4, `FiveSeedForest.bstPart1Base17From10Slice5, `FiveSeedForest.bstPart1Base17From10Slice6, `FiveSeedForest.bstPart1Base17From10Slice7, `FiveSeedForest.bstPart1Base17From10, `FiveSeedForest.bstPart1Base17From12Slice0, `FiveSeedForest.bstPart1Base17From12Slice1, `FiveSeedForest.bstPart1Base17From12Slice2, `FiveSeedForest.bstPart1Base17From12Slice3, `FiveSeedForest.bstPart1Base17From12Slice4, `FiveSeedForest.bstPart1Base17From12Slice5, `FiveSeedForest.bstPart1Base17From12Slice6, `FiveSeedForest.bstPart1Base17From12Slice7, `FiveSeedForest.bstPart1Base17From12Slice8, `FiveSeedForest.bstPart1Base17From12Slice9, `FiveSeedForest.bstPart1Base17From12Slice10, `FiveSeedForest.bstPart1Base17From12Slice11, `FiveSeedForest.bstPart1Base17From12, `FiveSeedForest.bstPart1Base19From13Slice0, `FiveSeedForest.bstPart1Base19From13Slice1, `FiveSeedForest.bstPart1Base19From13Slice2, `FiveSeedForest.bstPart1Base19From13Slice3, `FiveSeedForest.bstPart1Base19From13Slice4, `FiveSeedForest.bstPart1Base19From13Slice5, `FiveSeedForest.bstPart1Base19From13Slice6, `FiveSeedForest.bstPart1Base19From13, `FiveSeedForest.bstPart1Base53From18Slice0, `FiveSeedForest.bstPart1Base53From18Slice1, `FiveSeedForest.bstPart1Base53From18Slice2, `FiveSeedForest.bstPart1Base53From18, `FiveSeedForest.bstPart1Base79From12Slice0, `FiveSeedForest.bstPart1Base79From12Slice1, `FiveSeedForest.bstPart1Base79From12Slice2, `FiveSeedForest.bstPart1Base79From12Slice3, `FiveSeedForest.bstPart1Base79From12Slice4, `FiveSeedForest.bstPart1Base79From12Slice5, `FiveSeedForest.bstPart1Base79From12, `FiveSeedForest.bstPart2Base11From12Slice0, `FiveSeedForest.bstPart2Base11From12Slice1, `FiveSeedForest.bstPart2Base11From12Slice2, `FiveSeedForest.bstPart2Base11From12Slice3, `FiveSeedForest.bstPart2Base11From12Slice4, `FiveSeedForest.bstPart2Base11From12Slice5, `FiveSeedForest.bstPart2Base11From12, `FiveSeedForest.bstPart2Base17From09Slice0, `FiveSeedForest.bstPart2Base17From09Slice1, `FiveSeedForest.bstPart2Base17From09Slice2, `FiveSeedForest.bstPart2Base17From09Slice3, `FiveSeedForest.bstPart2Base17From09Slice4, `FiveSeedForest.bstPart2Base17From09Slice5, `FiveSeedForest.bstPart2Base17From09Slice6, `FiveSeedForest.bstPart2Base17From09Slice7, `FiveSeedForest.bstPart2Base17From09Slice8, `FiveSeedForest.bstPart2Base17From09Slice9, `FiveSeedForest.bstPart2Base17From09Slice10, `FiveSeedForest.bstPart2Base17From09, `FiveSeedForest.bstPart2Base19From13Slice0, `FiveSeedForest.bstPart2Base19From13Slice1, `FiveSeedForest.bstPart2Base19From13Slice2, `FiveSeedForest.bstPart2Base19From13Slice3, `FiveSeedForest.bstPart2Base19From13, `FiveSeedForest.bstPart2Base53From18Slice0, `FiveSeedForest.bstPart2Base53From18Slice1, `FiveSeedForest.bstPart2Base53From18Slice2, `FiveSeedForest.bstPart2Base53From18, `FiveSeedForest.bstPart2Base79From12Slice0, `FiveSeedForest.bstPart2Base79From12Slice1, `FiveSeedForest.bstPart2Base79From12Slice2, `FiveSeedForest.bstPart2Base79From12Slice3, `FiveSeedForest.bstPart2Base79From12, `FiveSeedForest.bst_base17, `FiveSeedForest.bst_table, `FiveSeedForest.bst_exclude, `FiveSeedForest.bst_test, `FiveSeedForest.bst_all, `FiveSeedForest.bst_nine, `FiveSeedForest.bst_complete, `FiveSeedForest.bst_raise] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
