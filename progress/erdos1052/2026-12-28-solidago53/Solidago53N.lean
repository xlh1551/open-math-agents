import Solidago53M

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_10 : sdqBatch false (sgoRows false) 243 251 = true := by
  decide +kernel

theorem sldx_1_11 : sdqBatch false (sgoRows false) 252 253 = true := by
  decide +kernel

theorem sldx_1_12 : sdqBatch false (sgoRows false) 254 254 = true := by
  decide +kernel

#print axioms sldx_1_10
#print axioms sldx_1_11
#print axioms sldx_1_12

end FiveSeedForest
