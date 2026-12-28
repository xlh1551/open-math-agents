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
  for n in [`FiveSeedForest.psf08_t00031, `FiveSeedForest.psf08_t00032, `FiveSeedForest.psf08_t00027, `FiveSeedForest.psf08_t00010, `FiveSeedForest.psf08_t00000_batch, `FiveSeedForest.psf08_t00000, `FiveSeedForest.psf08_t00003, `FiveSeedForest.psf08_t00016, `FiveSeedForest.psf08_t00012, `FiveSeedForest.psf08_t00024, `FiveSeedForest.psf08_t00001_batch, `FiveSeedForest.psf08_t00001, `FiveSeedForest.psf08_t00026, `FiveSeedForest.psf08_t00014, `FiveSeedForest.psf08_t00005, `FiveSeedForest.psf08_t00007, `FiveSeedForest.psf08_t00018, `FiveSeedForest.psf08_t00020, `FiveSeedForest.psf08_t00022, `FiveSeedForest.psf08_t00009, `FiveSeedForest.psf08_t00002, `FiveSeedForest.psf08_t00004, `FiveSeedForest.psf08_t00006, `FiveSeedForest.psf08_t00008, `FiveSeedForest.psf08_t00011, `FiveSeedForest.psf08_t00013, `FiveSeedForest.psf08_t00015, `FiveSeedForest.psf08_t00017, `FiveSeedForest.psf08_t00019, `FiveSeedForest.psf08_t00021, `FiveSeedForest.psf08_t00023, `FiveSeedForest.psf08_t00025, `FiveSeedForest.psf08_t00028, `FiveSeedForest.psf08_t00029] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
