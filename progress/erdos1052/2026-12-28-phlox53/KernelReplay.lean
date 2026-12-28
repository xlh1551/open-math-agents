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
  for n in [`FiveSeedForest.phx_pow, `FiveSeedForest.phx_fermat, `FiveSeedForest.phx_orr, `FiveSeedForest.phx_line, `FiveSeedForest.phx_scan, `FiveSeedForest.phx_gen, `FiveSeedForest.phx_all, `FiveSeedForest.phx_visit, `FiveSeedForest.phx_run, `FiveSeedForest.phx_done, `FiveSeedForest.phx_block, `FiveSeedForest.psf13_t00016_batch, `FiveSeedForest.psf13_t00016, `FiveSeedForest.psf13_t00023, `FiveSeedForest.psf13_t00033, `FiveSeedForest.psf13_t00005, `FiveSeedForest.psf13_t00011_batch, `FiveSeedForest.psf13_t00011, `FiveSeedForest.psf13_t00003, `FiveSeedForest.psf13_t00014, `FiveSeedForest.psf13_t00037, `FiveSeedForest.psf13_t00007, `FiveSeedForest.psf13_t00000_batch, `FiveSeedForest.psf13_t00000, `FiveSeedForest.psf13_t00009, `FiveSeedForest.psf13_t00019, `FiveSeedForest.psf13_t00026, `FiveSeedForest.psf13_t00028, `FiveSeedForest.psf13_t00031, `FiveSeedForest.psf13_t00001, `FiveSeedForest.psf13_t00017, `FiveSeedForest.psf13_t00035, `FiveSeedForest.psf13_t00021, `FiveSeedForest.psf13_t00012, `FiveSeedForest.psf13_t00002, `FiveSeedForest.psf13_t00004, `FiveSeedForest.psf13_t00006, `FiveSeedForest.psf13_t00008, `FiveSeedForest.psf13_t00010, `FiveSeedForest.psf13_t00013, `FiveSeedForest.psf13_t00015, `FiveSeedForest.psf13_t00018, `FiveSeedForest.psf13_t00020, `FiveSeedForest.psf13_t00022, `FiveSeedForest.psf13_t00024, `FiveSeedForest.psf13_t00025, `FiveSeedForest.psf13_t00027, `FiveSeedForest.psf13_t00029, `FiveSeedForest.psf13_t00030, `FiveSeedForest.psf13_t00032, `FiveSeedForest.psf13_t00034, `FiveSeedForest.psf13_t00036, `FiveSeedForest.psf13_t00038, `FiveSeedForest.psf13_t02751_batch, `FiveSeedForest.psf13_t02751, `FiveSeedForest.psf13_t02753, `FiveSeedForest.psf13_t03024, `FiveSeedForest.psf13_t04010, `FiveSeedForest.psf13_t04012, `FiveSeedForest.psf13_t02757, `FiveSeedForest.psf13_t04007, `FiveSeedForest.psf13_t04015, `FiveSeedForest.psf13_t04017, `FiveSeedForest.psf13_t04019, `FiveSeedForest.psf13_t04021, `FiveSeedForest.psf13_t04023, `FiveSeedForest.psf13_t04025_batch, `FiveSeedForest.psf13_t04025, `FiveSeedForest.psf13_t02755, `FiveSeedForest.psf13_t04005, `FiveSeedForest.psf13_t02759, `FiveSeedForest.psf13_t03022, `FiveSeedForest.phx_free, `FiveSeedForest.phx_split, `FiveSeedForest.phx_next, `FiveSeedForest.phx_reached, `FiveSeedForest.phx_start, `FiveSeedForest.phx_paid, `FiveSeedForest.phx_unique, `FiveSeedForest.phx_exact, `FiveSeedForest.phx_records, `FiveSeedForest.phx_front, `FiveSeedForest.phx_complete, `FiveSeedForest.phx_pending, `FiveSeedForest.phx_forced] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
