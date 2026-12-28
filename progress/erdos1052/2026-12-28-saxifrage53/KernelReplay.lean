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
  for n in [`FiveSeedForest.psf13_t02282, `FiveSeedForest.psf13_t02278_batch, `FiveSeedForest.psf13_t02278, `FiveSeedForest.psf13_t02280, `FiveSeedForest.psf13_t02264, `FiveSeedForest.psf13_t02266, `FiveSeedForest.psf13_t02268, `FiveSeedForest.psf13_t02275, `FiveSeedForest.psf13_t02270, `FiveSeedForest.psf13_t02271, `FiveSeedForest.psf13_t02272, `FiveSeedForest.psf13_t02273, `FiveSeedForest.psf13_t02274, `FiveSeedForest.psf13_t02276, `FiveSeedForest.psf13_t02277, `FiveSeedForest.psf13_t02279, `FiveSeedForest.psf13_t02281, `FiveSeedForest.psf13_t02295_batch, `FiveSeedForest.psf13_t02295, `FiveSeedForest.psf13_t02293, `FiveSeedForest.psf13_t02283, `FiveSeedForest.psf13_t02285, `FiveSeedForest.psf13_t02289, `FiveSeedForest.psf13_t02291, `FiveSeedForest.psf13_t02287, `FiveSeedForest.psf13_t02297, `FiveSeedForest.psf13_t02284, `FiveSeedForest.psf13_t02286, `FiveSeedForest.psf13_t02288, `FiveSeedForest.psf13_t02290, `FiveSeedForest.psf13_t02292, `FiveSeedForest.psf13_t02294, `FiveSeedForest.psf13_t02296, `FiveSeedForest.psf13_t02298, `FiveSeedForest.psf13_t02299, `FiveSeedForest.psf13_t02300, `FiveSeedForest.psf13_t02301, `FiveSeedForest.psf13_t02302, `FiveSeedForest.psf13_t02303, `FiveSeedForest.psf13_t02304, `FiveSeedForest.psf13_t02305, `FiveSeedForest.psf13_t02306, `FiveSeedForest.psf13_t02307, `FiveSeedForest.psf13_t02308, `FiveSeedForest.psf13_t02309, `FiveSeedForest.psf13_t02310, `FiveSeedForest.psf13_t02311, `FiveSeedForest.psf13_t02312, `FiveSeedForest.psf13_t02313, `FiveSeedForest.psf13_t02314, `FiveSeedForest.psf13_t02315, `FiveSeedForest.psf13_t02316, `FiveSeedForest.psf13_t02331_batch, `FiveSeedForest.psf13_t02331, `FiveSeedForest.psf13_t02334, `FiveSeedForest.psf13_t02323, `FiveSeedForest.psf13_t02325, `FiveSeedForest.psf13_t02329, `FiveSeedForest.psf13_t02336_batch, `FiveSeedForest.psf13_t02336, `FiveSeedForest.psf13_t02327, `FiveSeedForest.psf13_t02339, `FiveSeedForest.psf13_t02332, `FiveSeedForest.psf13_t02337_batch, `FiveSeedForest.psf13_t02337, `FiveSeedForest.psf13_t02321, `FiveSeedForest.psf13_t02317, `FiveSeedForest.psf13_t02318, `FiveSeedForest.psf13_t02319, `FiveSeedForest.psf13_t02320, `FiveSeedForest.psf13_t02322, `FiveSeedForest.psf13_t02324, `FiveSeedForest.psf13_t02326, `FiveSeedForest.psf13_t02328, `FiveSeedForest.psf13_t02330, `FiveSeedForest.psf13_t02333, `FiveSeedForest.psf13_t02335, `FiveSeedForest.psf13_t02338, `FiveSeedForest.psf13_t02340, `FiveSeedForest.psf13_t02341, `FiveSeedForest.psf13_t02342, `FiveSeedForest.psf13_t02343, `FiveSeedForest.psf13_t02344, `FiveSeedForest.psf13_t02345, `FiveSeedForest.psf13_t02346, `FiveSeedForest.psf13_t02347, `FiveSeedForest.psf13_t02348, `FiveSeedForest.psf13_t02349, `FiveSeedForest.psf13_t02350, `FiveSeedForest.psf13_t02351, `FiveSeedForest.psf13_t02352, `FiveSeedForest.psf13_t02394, `FiveSeedForest.psf13_t02384, `FiveSeedForest.psf13_t02374_batch, `FiveSeedForest.psf13_t02374, `FiveSeedForest.psf13_t02410, `FiveSeedForest.psf13_t02366, `FiveSeedForest.psf13_t02361, `FiveSeedForest.psf13_t02376, `FiveSeedForest.psf13_t02368, `FiveSeedForest.psf13_t02395_batch, `FiveSeedForest.psf13_t02395, `FiveSeedForest.psf13_t02405, `FiveSeedForest.psf13_t02385, `FiveSeedForest.psf13_t02397, `FiveSeedForest.psf13_t02391, `FiveSeedForest.psf13_t02403, `FiveSeedForest.psf13_t02389, `FiveSeedForest.psf13_t02401, `FiveSeedForest.psf13_t02382, `FiveSeedForest.psf13_t02380, `FiveSeedForest.psf13_t02359, `FiveSeedForest.psf13_t02363, `FiveSeedForest.psf13_t02370_batch, `FiveSeedForest.psf13_t02370, `FiveSeedForest.psf13_t02372, `FiveSeedForest.psf13_t02378, `FiveSeedForest.psf13_t02387, `FiveSeedForest.psf13_t02399, `FiveSeedForest.psf13_t02408, `FiveSeedForest.psf13_t02353, `FiveSeedForest.psf13_t02354, `FiveSeedForest.psf13_t02355, `FiveSeedForest.psf13_t02356, `FiveSeedForest.psf13_t02357, `FiveSeedForest.psf13_t02358, `FiveSeedForest.psf13_t02360, `FiveSeedForest.psf13_t02362, `FiveSeedForest.psf13_t02364, `FiveSeedForest.psf13_t02365, `FiveSeedForest.psf13_t02367, `FiveSeedForest.psf13_t02369, `FiveSeedForest.psf13_t02371, `FiveSeedForest.psf13_t02373, `FiveSeedForest.psf13_t02375, `FiveSeedForest.psf13_t02377, `FiveSeedForest.psf13_t02379, `FiveSeedForest.psf13_t02381, `FiveSeedForest.psf13_t02383, `FiveSeedForest.psf13_t02386, `FiveSeedForest.psf13_t02388, `FiveSeedForest.psf13_t02390, `FiveSeedForest.psf13_t02392, `FiveSeedForest.psf13_t02393, `FiveSeedForest.psf13_t02396, `FiveSeedForest.psf13_t02398, `FiveSeedForest.psf13_t02400, `FiveSeedForest.psf13_t02402, `FiveSeedForest.psf13_t02404, `FiveSeedForest.psf13_t02406, `FiveSeedForest.psf13_t02407, `FiveSeedForest.psf13_t02409, `FiveSeedForest.psf13_t02411, `FiveSeedForest.psf13_t02446, `FiveSeedForest.psf13_t02421_batch, `FiveSeedForest.psf13_t02421, `FiveSeedForest.psf13_t02433, `FiveSeedForest.psf13_t02431, `FiveSeedForest.psf13_t02444, `FiveSeedForest.psf13_t02439, `FiveSeedForest.psf13_t02413, `FiveSeedForest.psf13_t02423, `FiveSeedForest.psf13_t02429, `FiveSeedForest.psf13_t02427, `FiveSeedForest.psf13_t02415, `FiveSeedForest.psf13_t02435_batch, `FiveSeedForest.psf13_t02435, `FiveSeedForest.psf13_t02442, `FiveSeedForest.psf13_t02449, `FiveSeedForest.psf13_t02451, `FiveSeedForest.psf13_t02417, `FiveSeedForest.psf13_t02419, `FiveSeedForest.psf13_t02425, `FiveSeedForest.psf13_t02412, `FiveSeedForest.psf13_t02414, `FiveSeedForest.psf13_t02416, `FiveSeedForest.psf13_t02418, `FiveSeedForest.psf13_t02420, `FiveSeedForest.psf13_t02422, `FiveSeedForest.psf13_t02424, `FiveSeedForest.psf13_t02426, `FiveSeedForest.psf13_t02428, `FiveSeedForest.psf13_t02430, `FiveSeedForest.psf13_t02432, `FiveSeedForest.psf13_t02434, `FiveSeedForest.psf13_t02436, `FiveSeedForest.psf13_t02437, `FiveSeedForest.psf13_t02438, `FiveSeedForest.psf13_t02441, `FiveSeedForest.psf13_t02443, `FiveSeedForest.psf13_t02445, `FiveSeedForest.psf13_t02447, `FiveSeedForest.psf13_t02448, `FiveSeedForest.psf13_t02450, `FiveSeedForest.psf13_t02452, `FiveSeedForest.sxf_exact, `FiveSeedForest.sxf_record, `FiveSeedForest.sxf_front, `FiveSeedForest.sxf_cases, `FiveSeedForest.sxf_forced, `FiveSeedForest.sxf_lower, `FiveSeedForest.sxf_complete] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do
      throw <| IO.userError s!"Missing kernel theorem {n}"
  IO.println s!"Omitted {helpers} compiler-generated partial recursion helpers"
  IO.println s!"Kernel checked {count} constants including {proofs} theorem declarations"
