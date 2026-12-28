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
  for n in [`FiveSeedForest.psf08_t00033, `FiveSeedForest.psf08_t00034, `FiveSeedForest.psf08_t00035, `FiveSeedForest.psf08_t00036, `FiveSeedForest.psf08_t00037, `FiveSeedForest.psf08_t00038, `FiveSeedForest.psf08_t00039, `FiveSeedForest.psf08_t00040, `FiveSeedForest.psf08_t00041, `FiveSeedForest.psf08_t00042, `FiveSeedForest.psf08_t00043, `FiveSeedForest.psf08_t00044, `FiveSeedForest.psf08_t00045, `FiveSeedForest.psf08_t00046, `FiveSeedForest.psf08_t00047, `FiveSeedForest.psf08_t00048, `FiveSeedForest.psf08_t00049, `FiveSeedForest.psf08_t00050, `FiveSeedForest.psf08_t00051, `FiveSeedForest.psf08_t00052, `FiveSeedForest.psf08_t00053, `FiveSeedForest.psf08_t00054, `FiveSeedForest.psf08_t00055, `FiveSeedForest.psf08_t00056, `FiveSeedForest.psf08_t00057, `FiveSeedForest.psf08_t00058, `FiveSeedForest.psf08_t00059, `FiveSeedForest.psf08_t00060, `FiveSeedForest.psf08_t00061, `FiveSeedForest.psf08_t00062, `FiveSeedForest.psf08_t00063, `FiveSeedForest.psf08_t00064, `FiveSeedForest.psf08_t00065, `FiveSeedForest.psf08_t00067, `FiveSeedForest.psf08_t00068, `FiveSeedForest.psf08_t00069, `FiveSeedForest.psf08_t00080_batch, `FiveSeedForest.psf08_t00080, `FiveSeedForest.psf08_t00074, `FiveSeedForest.psf08_t00076, `FiveSeedForest.psf08_t00078, `FiveSeedForest.psf08_t00082, `FiveSeedForest.psf08_t00070, `FiveSeedForest.psf08_t00071, `FiveSeedForest.psf08_t00072, `FiveSeedForest.psf08_t00073, `FiveSeedForest.psf08_t00075, `FiveSeedForest.psf08_t00077, `FiveSeedForest.psf08_t00079, `FiveSeedForest.psf08_t00081, `FiveSeedForest.psf08_t00083, `FiveSeedForest.psf08_t00096_batch, `FiveSeedForest.psf08_t00096, `FiveSeedForest.psf08_t00088, `FiveSeedForest.psf08_t00090, `FiveSeedForest.psf08_t00092, `FiveSeedForest.psf08_t00098, `FiveSeedForest.psf08_t00086, `FiveSeedForest.psf08_t00084, `FiveSeedForest.psf08_t00085, `FiveSeedForest.psf08_t00087, `FiveSeedForest.psf08_t00089, `FiveSeedForest.psf08_t00091, `FiveSeedForest.psf08_t00093, `FiveSeedForest.psf08_t00097, `FiveSeedForest.psf08_t00106_batch, `FiveSeedForest.psf08_t00106, `FiveSeedForest.psf08_t00102, `FiveSeedForest.psf08_t00111, `FiveSeedForest.psf08_t00104, `FiveSeedForest.psf08_t00108, `FiveSeedForest.psf08_t00099, `FiveSeedForest.psf08_t00100, `FiveSeedForest.psf08_t00101, `FiveSeedForest.psf08_t00103, `FiveSeedForest.psf08_t00105, `FiveSeedForest.psf08_t00107, `FiveSeedForest.psf08_t00109, `FiveSeedForest.psf08_t00110, `FiveSeedForest.psf08_t00112, `FiveSeedForest.psf08_t00128_batch, `FiveSeedForest.psf08_t00128, `FiveSeedForest.psf08_t00120, `FiveSeedForest.psf08_t00116, `FiveSeedForest.psf08_t00122, `FiveSeedForest.psf08_t00124, `FiveSeedForest.psf08_t00126, `FiveSeedForest.psf08_t00118, `FiveSeedForest.psf08_t00113, `FiveSeedForest.psf08_t00114, `FiveSeedForest.psf08_t00115, `FiveSeedForest.psf08_t00117, `FiveSeedForest.psf08_t00119, `FiveSeedForest.psf08_t00121, `FiveSeedForest.psf08_t00123, `FiveSeedForest.psf08_t00125, `FiveSeedForest.psf08_t00127, `FiveSeedForest.psf08_t00129, `FiveSeedForest.psf08_t00130, `FiveSeedForest.psf08_t00164_batch, `FiveSeedForest.psf08_t00164, `FiveSeedForest.psf08_t00141, `FiveSeedForest.psf08_t00168, `FiveSeedForest.psf08_t00170, `FiveSeedForest.psf08_t00172, `FiveSeedForest.psf08_t00158_batch, `FiveSeedForest.psf08_t00158, `FiveSeedForest.psf08_t00166, `FiveSeedForest.psf08_t00154, `FiveSeedForest.psf08_t00192, `FiveSeedForest.psf08_t00174, `FiveSeedForest.psf08_t00176, `FiveSeedForest.psf08_t00178, `FiveSeedForest.psf08_t00180, `FiveSeedForest.psf08_t00184, `FiveSeedForest.psf08_t00186, `FiveSeedForest.psf08_t00131_batch, `FiveSeedForest.psf08_t00131, `FiveSeedForest.psf08_t00162, `FiveSeedForest.psf08_t00133, `FiveSeedForest.psf08_t00190, `FiveSeedForest.psf08_t00135, `FiveSeedForest.psf08_t00137, `FiveSeedForest.psf08_t00139, `FiveSeedForest.psf08_t00145, `FiveSeedForest.psf08_t00147, `FiveSeedForest.psf08_t00150, `FiveSeedForest.psf08_t00152, `FiveSeedForest.psf08_t00156, `FiveSeedForest.psf08_t00160_batch, `FiveSeedForest.psf08_t00160, `FiveSeedForest.psf08_t00182, `FiveSeedForest.psf08_t00188, `FiveSeedForest.psf08_t00132, `FiveSeedForest.psf08_t00134, `FiveSeedForest.psf08_t00136, `FiveSeedForest.psf08_t00138, `FiveSeedForest.psf08_t00140, `FiveSeedForest.psf08_t00142, `FiveSeedForest.psf08_t00143, `FiveSeedForest.psf08_t00144, `FiveSeedForest.psf08_t00146, `FiveSeedForest.psf08_t00148, `FiveSeedForest.psf08_t00149, `FiveSeedForest.psf08_t00151, `FiveSeedForest.psf08_t00153, `FiveSeedForest.psf08_t00155, `FiveSeedForest.psf08_t00157, `FiveSeedForest.psf08_t00159, `FiveSeedForest.psf08_t00161, `FiveSeedForest.psf08_t00163, `FiveSeedForest.psf08_t00165, `FiveSeedForest.psf08_t00167, `FiveSeedForest.psf08_t00169, `FiveSeedForest.psf08_t00171, `FiveSeedForest.psf08_t00173, `FiveSeedForest.psf08_t00175, `FiveSeedForest.psf08_t00177, `FiveSeedForest.psf08_t00179, `FiveSeedForest.psf08_t00181, `FiveSeedForest.psf08_t00183, `FiveSeedForest.psf08_t00185, `FiveSeedForest.psf08_t00187, `FiveSeedForest.psf08_t00189, `FiveSeedForest.psf08_t00191, `FiveSeedForest.psf08_t00193, `FiveSeedForest.pst_low, `FiveSeedForest.pst_complete, `FiveSeedForest.pst_pending] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
