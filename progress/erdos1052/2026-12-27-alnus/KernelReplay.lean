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
  for n in [`FiveSeedForest.aln_tangent, `FiveSeedForest.aln_two, `FiveSeedForest.aln_slopes, `FiveSeedForest.aln_point, `FiveSeedForest.aln_inj, `FiveSeedForest.aln_conic, `FiveSeedForest.aln_pull, `FiveSeedForest.aln_pull_injective, `FiveSeedForest.aln_hits, `FiveSeedForest.aln_reduce, `FiveSeedForest.aln_density, `FiveSeedForest.aln_survivor, `FiveSeedForest.aln_prime_avoid, `FiveSeedForest.aln_formula, `FiveSeedForest.aln_mean, `FiveSeedForest.aln_square, `FiveSeedForest.aln_absolute, `FiveSeedForest.aln_bounds, `FiveSeedForest.aln_line, `FiveSeedForest.aln_repeat, `FiveSeedForest.aln_box_mono, `FiveSeedForest.aln_boundary, `FiveSeedForest.aln_ready_union, `FiveSeedForest.aln_mass_pos, `FiveSeedForest.aln_per, `FiveSeedForest.aln_cross, `FiveSeedForest.aln_local_abs, `FiveSeedForest.aln_tail, `FiveSeedForest.aln_double, `FiveSeedForest.aln_total, `FiveSeedForest.aln_receive, `FiveSeedForest.aln_period_prod, `FiveSeedForest.aln_combine, `FiveSeedForest.aln_product, `FiveSeedForest.aln_absolute_product, `FiveSeedForest.aln_signed_product, `FiveSeedForest.aln_correlation, `FiveSeedForest.aln_sieve, `FiveSeedForest.aln_prime_sieve] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
