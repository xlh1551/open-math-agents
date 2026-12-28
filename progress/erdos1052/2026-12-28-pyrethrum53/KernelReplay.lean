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
  for n in [`FiveSeedForest.pyt_ratio, `FiveSeedForest.pyt_grow, `FiveSeedForest.pyt_radius, `FiveSeedForest.pyt_reduce, `FiveSeedForest.pyt_tier, `FiveSeedForest.pyt_clear, `FiveSeedForest.pyt_last, `FiveSeedForest.pyt_child, `FiveSeedForest.pyt_visit, `FiveSeedForest.pyt_run, `FiveSeedForest.pyt_done, `FiveSeedForest.pyt_block, `FiveSeedForest.psf13_t03037, `FiveSeedForest.psf13_t03026_batch, `FiveSeedForest.psf13_t03026, `FiveSeedForest.psf13_t03033, `FiveSeedForest.psf13_t03044, `FiveSeedForest.psf13_t03035, `FiveSeedForest.psf13_t03031, `FiveSeedForest.psf13_t03029, `FiveSeedForest.psf13_t03040, `FiveSeedForest.psf13_t03046, `FiveSeedForest.psf13_t03048, `FiveSeedForest.psf13_t03050, `FiveSeedForest.psf13_t03027_batch, `FiveSeedForest.psf13_t03027, `FiveSeedForest.psf13_t03042, `FiveSeedForest.psf13_t03038, `FiveSeedForest.psf13_t03028, `FiveSeedForest.psf13_t03030, `FiveSeedForest.psf13_t03032, `FiveSeedForest.psf13_t03034, `FiveSeedForest.psf13_t03036, `FiveSeedForest.psf13_t03039, `FiveSeedForest.psf13_t03041, `FiveSeedForest.psf13_t03043, `FiveSeedForest.psf13_t03045, `FiveSeedForest.psf13_t03047, `FiveSeedForest.psf13_t03049, `FiveSeedForest.psf13_t03051, `FiveSeedForest.psf13_t03052, `FiveSeedForest.psf13_t03053, `FiveSeedForest.psf13_t03054, `FiveSeedForest.psf13_t03055, `FiveSeedForest.psf13_t03056] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
