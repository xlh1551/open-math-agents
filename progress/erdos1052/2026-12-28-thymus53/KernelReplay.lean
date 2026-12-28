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
  for n in [`FiveSeedForest.tmx_rows, `FiveSeedForest.tmx_keys, `FiveSeedForest.tmx_transfer, `FiveSeedForest.tmx_root, `FiveSeedForest.tmx_reject, `FiveSeedForest.tmx_ready_A, `FiveSeedForest.tmx_ready_B, `FiveSeedForest.tmx_ready_C, `FiveSeedForest.tmx_ready_D, `FiveSeedForest.tmx_ready_E, `FiveSeedForest.tmx_ready_F, `FiveSeedForest.tmx_ready_G, `FiveSeedForest.tmx_ready_H, `FiveSeedForest.tmx_ready_I, `FiveSeedForest.tmx_ready_J, `FiveSeedForest.tmx_ready_K, `FiveSeedForest.tmx_ready_L, `FiveSeedForest.tmx_ready_M, `FiveSeedForest.tmx_ready_N, `FiveSeedForest.tmx_test_A, `FiveSeedForest.tmx_test_D, `FiveSeedForest.tmx_test_B, `FiveSeedForest.tmx_test_C, `FiveSeedForest.tmx_test_E, `FiveSeedForest.tmx_test_F, `FiveSeedForest.tmx_test_H, `FiveSeedForest.tmx_test_I, `FiveSeedForest.tmx_test_J, `FiveSeedForest.tmx_test_G, `FiveSeedForest.tmx_test_K, `FiveSeedForest.tmx_test_L, `FiveSeedForest.tmxM_same, `FiveSeedForest.tmxM_join, `FiveSeedForest.tmxM_bin_00, `FiveSeedForest.tmxM_bin_01, `FiveSeedForest.tmxM_bin_02, `FiveSeedForest.tmxN_same, `FiveSeedForest.tmxN_join, `FiveSeedForest.tmxN_bin_00, `FiveSeedForest.tmxN_bin_01, `FiveSeedForest.tmxN_bin_02, `FiveSeedForest.tmxN_bin_03, `FiveSeedForest.tmxN_bin_04, `FiveSeedForest.tmxM_root, `FiveSeedForest.tmx_test_M, `FiveSeedForest.tmxN_root, `FiveSeedForest.tmx_test_N, `FiveSeedForest.tmx_ready, `FiveSeedForest.tmx_test, `FiveSeedForest.tmx_select, `FiveSeedForest.tmx_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
