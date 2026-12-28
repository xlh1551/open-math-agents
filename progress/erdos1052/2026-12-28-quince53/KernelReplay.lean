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
  for n in [`FiveSeedForest.qnc_paid, `FiveSeedForest.qnc_exact, `FiveSeedForest.psf13_t03881_batch, `FiveSeedForest.psf13_t03881, `FiveSeedForest.psf13_t03905, `FiveSeedForest.psf13_t03895, `FiveSeedForest.psf13_t03903, `FiveSeedForest.psf13_t03885, `FiveSeedForest.psf13_t03883, `FiveSeedForest.psf13_t03891, `FiveSeedForest.psf13_t03898, `FiveSeedForest.psf13_t03878, `FiveSeedForest.psf13_t03892_batch, `FiveSeedForest.psf13_t03892, `FiveSeedForest.psf13_t03899, `FiveSeedForest.psf13_t03901_batch, `FiveSeedForest.psf13_t03901, `FiveSeedForest.psf13_t03880, `FiveSeedForest.psf13_t03887_batch, `FiveSeedForest.psf13_t03887, `FiveSeedForest.psf13_t03889, `FiveSeedForest.psf13_t03882, `FiveSeedForest.psf13_t03884, `FiveSeedForest.psf13_t03886, `FiveSeedForest.psf13_t03888, `FiveSeedForest.psf13_t03890, `FiveSeedForest.psf13_t03893, `FiveSeedForest.psf13_t03894, `FiveSeedForest.psf13_t03896, `FiveSeedForest.psf13_t03900, `FiveSeedForest.psf13_t03902, `FiveSeedForest.psf13_t03904, `FiveSeedForest.psf13_t03906, `FiveSeedForest.psf13_t03915, `FiveSeedForest.psf13_t03917_batch, `FiveSeedForest.psf13_t03917, `FiveSeedForest.psf13_t03941, `FiveSeedForest.psf13_t03911, `FiveSeedForest.psf13_t03913, `FiveSeedForest.psf13_t03925, `FiveSeedForest.psf13_t03931, `FiveSeedForest.psf13_t03923_batch, `FiveSeedForest.psf13_t03923, `FiveSeedForest.psf13_t03933, `FiveSeedForest.psf13_t03935, `FiveSeedForest.psf13_t03939, `FiveSeedForest.psf13_t03918, `FiveSeedForest.psf13_t03937_batch, `FiveSeedForest.psf13_t03937, `FiveSeedForest.psf13_t03929, `FiveSeedForest.psf13_t03908_batch, `FiveSeedForest.psf13_t03908, `FiveSeedForest.psf13_t03927, `FiveSeedForest.psf13_t03922_batch, `FiveSeedForest.psf13_t03922, `FiveSeedForest.psf13_t03920, `FiveSeedForest.psf13_t03919, `FiveSeedForest.psf13_t03921, `FiveSeedForest.psf13_t03924, `FiveSeedForest.psf13_t03926, `FiveSeedForest.psf13_t03928, `FiveSeedForest.psf13_t03930, `FiveSeedForest.psf13_t03932, `FiveSeedForest.psf13_t03934, `FiveSeedForest.psf13_t03936, `FiveSeedForest.psf13_t03938, `FiveSeedForest.psf13_t03940, `FiveSeedForest.psf13_t03942, `FiveSeedForest.psf13_t03956, `FiveSeedForest.psf13_t03976_batch, `FiveSeedForest.psf13_t03976, `FiveSeedForest.psf13_t03971, `FiveSeedForest.psf13_t04003, `FiveSeedForest.psf13_t03969, `FiveSeedForest.psf13_t03973_batch, `FiveSeedForest.psf13_t03973, `FiveSeedForest.psf13_t03957, `FiveSeedForest.psf13_t03948, `FiveSeedForest.psf13_t03945_batch, `FiveSeedForest.psf13_t03945, `FiveSeedForest.psf13_t03952, `FiveSeedForest.psf13_t03954, `FiveSeedForest.psf13_t03981, `FiveSeedForest.psf13_t03999, `FiveSeedForest.psf13_t03988, `FiveSeedForest.psf13_t03990, `FiveSeedForest.psf13_t04001, `FiveSeedForest.psf13_t03943_batch, `FiveSeedForest.psf13_t03943, `FiveSeedForest.psf13_t03965, `FiveSeedForest.psf13_t03995, `FiveSeedForest.psf13_t03950_batch, `FiveSeedForest.psf13_t03950, `FiveSeedForest.psf13_t03975, `FiveSeedForest.psf13_t03985, `FiveSeedForest.psf13_t03992, `FiveSeedForest.psf13_t03997, `FiveSeedForest.psf13_t03983, `FiveSeedForest.psf13_t03979, `FiveSeedForest.psf13_t03959, `FiveSeedForest.psf13_t03961, `FiveSeedForest.psf13_t03963, `FiveSeedForest.psf13_t03967, `FiveSeedForest.psf13_t03944, `FiveSeedForest.psf13_t03946, `FiveSeedForest.psf13_t03947, `FiveSeedForest.psf13_t03949, `FiveSeedForest.psf13_t03951, `FiveSeedForest.psf13_t03953, `FiveSeedForest.psf13_t03955, `FiveSeedForest.psf13_t03958, `FiveSeedForest.psf13_t03960, `FiveSeedForest.psf13_t03962, `FiveSeedForest.psf13_t03964, `FiveSeedForest.psf13_t03966, `FiveSeedForest.psf13_t03968, `FiveSeedForest.psf13_t03970, `FiveSeedForest.psf13_t03972, `FiveSeedForest.psf13_t03974, `FiveSeedForest.psf13_t03977, `FiveSeedForest.psf13_t03978, `FiveSeedForest.psf13_t03980, `FiveSeedForest.psf13_t03982, `FiveSeedForest.psf13_t03984, `FiveSeedForest.psf13_t03986, `FiveSeedForest.psf13_t03987, `FiveSeedForest.psf13_t03989, `FiveSeedForest.psf13_t03991, `FiveSeedForest.psf13_t03993, `FiveSeedForest.qnc_records, `FiveSeedForest.qnc_front, `FiveSeedForest.qnc_cases, `FiveSeedForest.qnc_pending, `FiveSeedForest.qnc_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
