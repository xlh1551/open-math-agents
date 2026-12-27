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
  for n in [`FiveSeedForest.avn_child, `FiveSeedForest.avn_live, `FiveSeedForest.avn_close, `FiveSeedForest.avn_finish, `FiveSeedForest.avn_prune, `FiveSeedForest.avn_subset, `FiveSeedForest.avn_leaf, `FiveSeedForest.avn_branch, `FiveSeedForest.avn_drop, `FiveSeedForest.avn_take, `FiveSeedForest.avn_last, `FiveSeedForest.avn_products, `FiveSeedForest.avn_options, `FiveSeedForest.avn_clear, `FiveSeedForest.avn_subs, `FiveSeedForest.avn_update, `FiveSeedForest.avn_list_child, `FiveSeedForest.avn_list_live, `FiveSeedForest.avn_list_finish, `FiveSeedForest.avn_from_list, `FiveSeedForest.avn_row0, `FiveSeedForest.avn_row4, `FiveSeedForest.avn_row7, `FiveSeedForest.avn_row8, `FiveSeedForest.avn_row9, `FiveSeedForest.avn_row10, `FiveSeedForest.avn_row11, `FiveSeedForest.avn_row12, `FiveSeedForest.avn_row14, `FiveSeedForest.avn_row15, `FiveSeedForest.avn_row16, `FiveSeedForest.avn_row17, `FiveSeedForest.avn_row18, `FiveSeedForest.avn_row22, `FiveSeedForest.avn_row23, `FiveSeedForest.avn_row24, `FiveSeedForest.avn_row26, `FiveSeedForest.avn_row27, `FiveSeedForest.avn_row28, `FiveSeedForest.avn_row29, `FiveSeedForest.avn_row31, `FiveSeedForest.avn_row32, `FiveSeedForest.avn_row33, `FiveSeedForest.avn_row36, `FiveSeedForest.avn_row37, `FiveSeedForest.avn_row38, `FiveSeedForest.avn_row39, `FiveSeedForest.avn_row40, `FiveSeedForest.avn_row41, `FiveSeedForest.avn_row43, `FiveSeedForest.avn_row44, `FiveSeedForest.avn_row45, `FiveSeedForest.avn_row46, `FiveSeedForest.avn_row47, `FiveSeedForest.avn_row50, `FiveSeedForest.avn_row51, `FiveSeedForest.avn_row52, `FiveSeedForest.avn_row53, `FiveSeedForest.avn_row55, `FiveSeedForest.avn_row57, `FiveSeedForest.avn_row61, `FiveSeedForest.avn_row62, `FiveSeedForest.avn_row63, `FiveSeedForest.avn_row64, `FiveSeedForest.avn_row68, `FiveSeedForest.avn_row69, `FiveSeedForest.avn_row70, `FiveSeedForest.avn_row72, `FiveSeedForest.avn_row73, `FiveSeedForest.avn_row74, `FiveSeedForest.avn_row76, `FiveSeedForest.avn_row77, `FiveSeedForest.avn_row78, `FiveSeedForest.avn_row81, `FiveSeedForest.avn_row85, `FiveSeedForest.avn_row86, `FiveSeedForest.avn_row87, `FiveSeedForest.avn_row89, `FiveSeedForest.avn_row91, `FiveSeedForest.avn_row92, `FiveSeedForest.avn_row93, `FiveSeedForest.avn_row94, `FiveSeedForest.avn_row95, `FiveSeedForest.avn_row96, `FiveSeedForest.avn_row98, `FiveSeedForest.avn_row99, `FiveSeedForest.avn_row100, `FiveSeedForest.avn_row103, `FiveSeedForest.avn_row104, `FiveSeedForest.avn_row107, `FiveSeedForest.avn_row108, `FiveSeedForest.avn_row109, `FiveSeedForest.avn_row113, `FiveSeedForest.avn_row116, `FiveSeedForest.avn_row117, `FiveSeedForest.avn_row118, `FiveSeedForest.avn_row119, `FiveSeedForest.avn_row120, `FiveSeedForest.avn_row1, `FiveSeedForest.avn_row2, `FiveSeedForest.avn_row5, `FiveSeedForest.avn_row13, `FiveSeedForest.avn_row20, `FiveSeedForest.avn_row21, `FiveSeedForest.avn_row25, `FiveSeedForest.avn_row30, `FiveSeedForest.avn_row42, `FiveSeedForest.avn_row48, `FiveSeedForest.avn_row54, `FiveSeedForest.avn_row56, `FiveSeedForest.avn_row58, `FiveSeedForest.avn_row66, `FiveSeedForest.avn_row71, `FiveSeedForest.avn_row75, `FiveSeedForest.avn_row79, `FiveSeedForest.avn_row82, `FiveSeedForest.avn_row83, `FiveSeedForest.avn_row88, `FiveSeedForest.avn_row90, `FiveSeedForest.avn_row97, `FiveSeedForest.avn_row101, `FiveSeedForest.avn_row102, `FiveSeedForest.avn_row105, `FiveSeedForest.avn_row106, `FiveSeedForest.avn_row110, `FiveSeedForest.avn_row114, `FiveSeedForest.avn_row34, `FiveSeedForest.avn_row35, `FiveSeedForest.avn_row49, `FiveSeedForest.avn_row59, `FiveSeedForest.avn_row60, `FiveSeedForest.avn_row67, `FiveSeedForest.avn_row80, `FiveSeedForest.avn_row111, `FiveSeedForest.avn_row115, `FiveSeedForest.avn_row84, `FiveSeedForest.avn_row3, `FiveSeedForest.avn_row19, `FiveSeedForest.avn_row6, `FiveSeedForest.avn_row112, `FiveSeedForest.avn_row65, `FiveSeedForest.avn_all, `FiveSeedForest.avn_empty, `FiveSeedForest.avn_result, `FiveSeedForest.avn_complete, `FiveSeedForest.avn_beyond, `FiveSeedForest.avn_three, `FiveSeedForest.avn_more] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
