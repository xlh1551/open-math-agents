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
  for n in [`FiveSeedForest.dgt_bound, `FiveSeedForest.dgt_safe, `FiveSeedForest.dgt_size, `FiveSeedForest.dgt_prime160201, `FiveSeedForest.dgt_prime11534473, `FiveSeedForest.dgt_prime692068381, `FiveSeedForest.dgt_prime2383, `FiveSeedForest.dgt_prime652943, `FiveSeedForest.dgt_prime8745518543, `FiveSeedForest.dgt_prime268662329640961, `FiveSeedForest.dgt_prime6761, `FiveSeedForest.dgt_prime25759, `FiveSeedForest.dgt_prime6279254532097, `FiveSeedForest.dgt_19, `FiveSeedForest.dgt_53, `FiveSeedForest.dgt_79, `FiveSeedForest.dgt_height, `FiveSeedForest.dgt_eight, `FiveSeedForest.dgt_prices, `FiveSeedForest.dgt_unit, `FiveSeedForest.dgt_product, `FiveSeedForest.dgt_save, `FiveSeedForest.dgt_vertex, `FiveSeedForest.dgt_weight, `FiveSeedForest.dgt_limit, `FiveSeedForest.dgt_spend, `FiveSeedForest.dgt_children, `FiveSeedForest.dgt_reduce, `FiveSeedForest.dgt_coeff, `FiveSeedForest.dgt_nine, `FiveSeedForest.dgt_extra, `FiveSeedForest.dgt_gain, `FiveSeedForest.dgt_fixed_nonneg, `FiveSeedForest.dgt_r, `FiveSeedForest.dgt_a, `FiveSeedForest.dgt_tests] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
