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
  for n in [`FiveSeedForest.kgl_word, `FiveSeedForest.kgl_table, `FiveSeedForest.kgl_mask, `FiveSeedForest.kgl_power, `FiveSeedForest.kgl_powers, `FiveSeedForest.kgl_low_hit, `FiveSeedForest.kgl_high_hit, `FiveSeedForest.kgl_count30, `FiveSeedForest.kgl_count24, `FiveSeedForest.kgl_count26, `FiveSeedForest.kgl_count28, `FiveSeedForest.kgl_count32, `FiveSeedForest.kgl_count34, `FiveSeedForest.kgl_count36, `FiveSeedForest.kgl_count38, `FiveSeedForest.kgl_count40, `FiveSeedForest.kgl_last, `FiveSeedForest.kgl_cancel, `FiveSeedForest.kgl_low_mask, `FiveSeedForest.kgl_half, `FiveSeedForest.kgl_positive, `FiveSeedForest.kgl_negative, `FiveSeedForest.kgl_lower, `FiveSeedForest.kgl_high_mask, `FiveSeedForest.kgl_upper_signed, `FiveSeedForest.kgl_upper, `FiveSeedForest.kgl_failure, `FiveSeedForest.kgl_cap, `FiveSeedForest.kgl_checked, `FiveSeedForest.kgl_height, `FiveSeedForest.kgl_width24, `FiveSeedForest.kgl_width26, `FiveSeedForest.kgl_width28, `FiveSeedForest.kgl_width30, `FiveSeedForest.kgl_width32, `FiveSeedForest.kgl_width34, `FiveSeedForest.kgl_width36, `FiveSeedForest.kgl_width38, `FiveSeedForest.kgl_width40, `FiveSeedForest.kgl_mod16_7, `FiveSeedForest.kgl_mod32_31, `FiveSeedForest.kgl_mod64_25, `FiveSeedForest.kgl_mod256_45, `FiveSeedForest.kgl_mod512_47, `FiveSeedForest.kgl_mod512_383, `FiveSeedForest.kgl_mod2048_15, `FiveSeedForest.kgl_mod4096_1359, `FiveSeedForest.kgl_mod4096_3071] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
