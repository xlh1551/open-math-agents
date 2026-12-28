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
  for n in [`FiveSeedForest.psf13_t02440, `FiveSeedForest.psf13_t01916, `FiveSeedForest.psf13_t00296, `FiveSeedForest.psf13_t00297, `FiveSeedForest.psf13_t00298, `FiveSeedForest.psf13_t00299, `FiveSeedForest.psf13_t00300, `FiveSeedForest.psf13_t00301, `FiveSeedForest.psf13_t00302, `FiveSeedForest.psf13_t00303, `FiveSeedForest.psf13_t00304, `FiveSeedForest.psf13_t00305, `FiveSeedForest.psf13_t00306, `FiveSeedForest.psf13_t00307, `FiveSeedForest.psf13_t00308, `FiveSeedForest.psf13_t00309, `FiveSeedForest.psf13_t00310, `FiveSeedForest.psf13_t00311, `FiveSeedForest.psf13_t00312, `FiveSeedForest.psf13_t00313, `FiveSeedForest.psf13_t00314, `FiveSeedForest.psf13_t00315, `FiveSeedForest.psf13_t00316, `FiveSeedForest.psf13_t00317, `FiveSeedForest.psf13_t00318, `FiveSeedForest.psf13_t00319, `FiveSeedForest.psf13_t00320, `FiveSeedForest.psf13_t00321, `FiveSeedForest.psf13_t00322, `FiveSeedForest.psf13_t00323, `FiveSeedForest.psf13_t00324, `FiveSeedForest.psf13_t00325, `FiveSeedForest.psf13_t00326, `FiveSeedForest.psf13_t00327, `FiveSeedForest.psf13_t00328, `FiveSeedForest.psf13_t00329, `FiveSeedForest.psf13_t00330, `FiveSeedForest.psf13_t00331, `FiveSeedForest.psf13_t00332, `FiveSeedForest.psf13_t00333, `FiveSeedForest.psf13_t00334, `FiveSeedForest.psf13_t00335, `FiveSeedForest.psf13_t00336, `FiveSeedForest.psf13_t00337, `FiveSeedForest.psf13_t00338, `FiveSeedForest.psf13_t00339, `FiveSeedForest.psf13_t00340, `FiveSeedForest.psf13_t00341] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
