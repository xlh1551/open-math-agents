import Solidago53P

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_17 : sdqBatch false (sgoRows false) 269 280 = true := by
  decide +kernel

theorem sldx_1_18 : sdqBatch false (sgoRows false) 281 282 = true := by
  decide +kernel

theorem sldx_1_19 : sdqBatch false (sgoRows false) 283 294 = true := by
  decide +kernel

theorem sldx_1_20 : sdqBatch false (sgoRows false) 295 296 = true := by
  decide +kernel

#print axioms sldx_1_17
#print axioms sldx_1_18
#print axioms sldx_1_19
#print axioms sldx_1_20

end FiveSeedForest
