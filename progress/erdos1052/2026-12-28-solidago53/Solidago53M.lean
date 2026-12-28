import Solidago53L

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_05 : sdqBatch false (sgoRows false) 228 230 = true := by
  decide +kernel

theorem sldx_1_06 : sdqBatch false (sgoRows false) 231 239 = true := by
  decide +kernel

theorem sldx_1_07 : sdqBatch false (sgoRows false) 240 240 = true := by
  decide +kernel

theorem sldx_1_08 : sdqBatch false (sgoRows false) 241 241 = true := by
  decide +kernel

theorem sldx_1_09 : sdqBatch false (sgoRows false) 242 242 = true := by
  decide +kernel

#print axioms sldx_1_05
#print axioms sldx_1_06
#print axioms sldx_1_07
#print axioms sldx_1_08
#print axioms sldx_1_09

end FiveSeedForest
