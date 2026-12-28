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
  for n in [`FiveSeedForest.psf13_t03067, `FiveSeedForest.psf13_t03084_batch, `FiveSeedForest.psf13_t03084, `FiveSeedForest.psf13_t03069, `FiveSeedForest.psf13_t03079, `FiveSeedForest.psf13_t03072, `FiveSeedForest.psf13_t03074, `FiveSeedForest.psf13_t03077, `FiveSeedForest.psf13_t03060, `FiveSeedForest.psf13_t03057_batch, `FiveSeedForest.psf13_t03057, `FiveSeedForest.psf13_t03064, `FiveSeedForest.psf13_t03066, `FiveSeedForest.psf13_t03058, `FiveSeedForest.psf13_t03059, `FiveSeedForest.psf13_t03061, `FiveSeedForest.psf13_t03062, `FiveSeedForest.psf13_t03063, `FiveSeedForest.psf13_t03065, `FiveSeedForest.psf13_t03068, `FiveSeedForest.psf13_t03070, `FiveSeedForest.psf13_t03071, `FiveSeedForest.psf13_t03073, `FiveSeedForest.psf13_t03075, `FiveSeedForest.psf13_t03076, `FiveSeedForest.psf13_t03078, `FiveSeedForest.psf13_t03080, `FiveSeedForest.psf13_t03081, `FiveSeedForest.psf13_t03082, `FiveSeedForest.psf13_t03083, `FiveSeedForest.psf13_t03087, `FiveSeedForest.psf13_t03105, `FiveSeedForest.psf13_t03120_batch, `FiveSeedForest.psf13_t03120, `FiveSeedForest.psf13_t03125, `FiveSeedForest.psf13_t03090, `FiveSeedForest.psf13_t03108, `FiveSeedForest.psf13_t03110, `FiveSeedForest.psf13_t03092, `FiveSeedForest.psf13_t03096, `FiveSeedForest.psf13_t03114, `FiveSeedForest.psf13_t03094, `FiveSeedForest.psf13_t03098, `FiveSeedForest.psf13_t03103, `FiveSeedForest.psf13_t03112, `FiveSeedForest.psf13_t03118_batch, `FiveSeedForest.psf13_t03118, `FiveSeedForest.psf13_t03100, `FiveSeedForest.psf13_t03116, `FiveSeedForest.psf13_t03122, `FiveSeedForest.psf13_t03127, `FiveSeedForest.psf13_t03129, `FiveSeedForest.psf13_t03131, `FiveSeedForest.psf13_t03106_batch, `FiveSeedForest.psf13_t03106, `FiveSeedForest.psf13_t03088, `FiveSeedForest.psf13_t03085, `FiveSeedForest.psf13_t03086, `FiveSeedForest.psf13_t03089, `FiveSeedForest.psf13_t03091, `FiveSeedForest.psf13_t03093, `FiveSeedForest.psf13_t03095, `FiveSeedForest.psf13_t03097, `FiveSeedForest.psf13_t03099, `FiveSeedForest.psf13_t03101, `FiveSeedForest.psf13_t03102, `FiveSeedForest.psf13_t03104, `FiveSeedForest.psf13_t03107, `FiveSeedForest.psf13_t03109, `FiveSeedForest.psf13_t03111, `FiveSeedForest.psf13_t03113, `FiveSeedForest.psf13_t03115, `FiveSeedForest.psf13_t03117, `FiveSeedForest.psf13_t03119, `FiveSeedForest.psf13_t03121, `FiveSeedForest.psf13_t03123, `FiveSeedForest.psf13_t03124, `FiveSeedForest.psf13_t03126, `FiveSeedForest.psf13_t03128, `FiveSeedForest.psf13_t03130, `FiveSeedForest.psf13_t03132, `FiveSeedForest.psf13_t03133, `FiveSeedForest.psf13_t03185, `FiveSeedForest.psf13_t03178, `FiveSeedForest.psf13_t03138_batch, `FiveSeedForest.psf13_t03138, `FiveSeedForest.psf13_t03162, `FiveSeedForest.psf13_t03164, `FiveSeedForest.psf13_t03154, `FiveSeedForest.psf13_t03194, `FiveSeedForest.psf13_t03142, `FiveSeedForest.psf13_t03148, `FiveSeedForest.psf13_t03150, `FiveSeedForest.psf13_t03168, `FiveSeedForest.psf13_t03170, `FiveSeedForest.psf13_t03140, `FiveSeedForest.psf13_t03144, `FiveSeedForest.psf13_t03134_batch, `FiveSeedForest.psf13_t03134, `FiveSeedForest.psf13_t03183, `FiveSeedForest.psf13_t03146, `FiveSeedForest.psf13_t03156, `FiveSeedForest.psf13_t03158, `FiveSeedForest.psf13_t03160, `FiveSeedForest.psf13_t03152_batch, `FiveSeedForest.psf13_t03152, `FiveSeedForest.psf13_t03137, `FiveSeedForest.psf13_t03166, `FiveSeedForest.psf13_t03175, `FiveSeedForest.psf13_t03180, `FiveSeedForest.psf13_t03187, `FiveSeedForest.psf13_t03189, `FiveSeedForest.psf13_t03192, `FiveSeedForest.psf13_t03197_batch, `FiveSeedForest.psf13_t03197, `FiveSeedForest.psf13_t03177, `FiveSeedForest.psf13_t03172, `FiveSeedForest.psf13_t03135, `FiveSeedForest.psf13_t03136, `FiveSeedForest.psf13_t03139, `FiveSeedForest.psf13_t03141, `FiveSeedForest.psf13_t03143, `FiveSeedForest.psf13_t03145, `FiveSeedForest.psf13_t03147, `FiveSeedForest.psf13_t03149, `FiveSeedForest.psf13_t03151, `FiveSeedForest.psf13_t03153, `FiveSeedForest.psf13_t03155, `FiveSeedForest.psf13_t03157, `FiveSeedForest.psf13_t03159, `FiveSeedForest.psf13_t03161, `FiveSeedForest.psf13_t03163, `FiveSeedForest.psf13_t03165, `FiveSeedForest.psf13_t03167, `FiveSeedForest.psf13_t03169, `FiveSeedForest.psf13_t03171, `FiveSeedForest.psf13_t03173, `FiveSeedForest.psf13_t03174, `FiveSeedForest.psf13_t03176, `FiveSeedForest.psf13_t03179, `FiveSeedForest.psf13_t03181, `FiveSeedForest.psf13_t03182, `FiveSeedForest.psf13_t03184, `FiveSeedForest.psf13_t03186, `FiveSeedForest.psf13_t03188, `FiveSeedForest.psf13_t03190, `FiveSeedForest.psf13_t03191, `FiveSeedForest.psf13_t03193, `FiveSeedForest.psf13_t03195, `FiveSeedForest.psf13_t03196, `FiveSeedForest.psf13_t03198, `FiveSeedForest.psf13_t03199, `FiveSeedForest.psf13_t03200, `FiveSeedForest.psf13_t03219_batch, `FiveSeedForest.psf13_t03219, `FiveSeedForest.psf13_t03215, `FiveSeedForest.psf13_t03223, `FiveSeedForest.psf13_t03207, `FiveSeedForest.psf13_t03205, `FiveSeedForest.psf13_t03221, `FiveSeedForest.psf13_t03209_batch, `FiveSeedForest.psf13_t03209, `FiveSeedForest.psf13_t03225, `FiveSeedForest.psf13_t03203_batch, `FiveSeedForest.psf13_t03203, `FiveSeedForest.psf13_t03227, `FiveSeedForest.psf13_t03213_batch, `FiveSeedForest.psf13_t03213, `FiveSeedForest.psf13_t03218, `FiveSeedForest.psf13_t03202_batch, `FiveSeedForest.psf13_t03202, `FiveSeedForest.psf13_t03211, `FiveSeedForest.psf13_t03201, `FiveSeedForest.psf13_t03204, `FiveSeedForest.psf13_t03206, `FiveSeedForest.psf13_t03208, `FiveSeedForest.psf13_t03210, `FiveSeedForest.psf13_t03212, `FiveSeedForest.psf13_t03214, `FiveSeedForest.psf13_t03216, `FiveSeedForest.psf13_t03217, `FiveSeedForest.psf13_t03220, `FiveSeedForest.psf13_t03222, `FiveSeedForest.psf13_t03224, `FiveSeedForest.psf13_t03226, `FiveSeedForest.psf13_t03228, `FiveSeedForest.psf13_t03229_batch, `FiveSeedForest.psf13_t03229, `FiveSeedForest.psf13_t03231, `FiveSeedForest.psf13_t03233_batch, `FiveSeedForest.psf13_t03233, `FiveSeedForest.psf13_t03236, `FiveSeedForest.psf13_t03230, `FiveSeedForest.psf13_t03232, `FiveSeedForest.psf13_t03234, `FiveSeedForest.psf13_t03235, `FiveSeedForest.psf13_t03237, `FiveSeedForest.rnc_rows, `FiveSeedForest.rnc_cover, `FiveSeedForest.rnc_price, `FiveSeedForest.rnc_numbers, `FiveSeedForest.rnc_count, `FiveSeedForest.rnc_cases, `FiveSeedForest.rnc_pending, `FiveSeedForest.rnc_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
