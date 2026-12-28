import Solidago53Q

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_21 : sdqBatch false (sgoRows false) 297 322 = true := by
  decide +kernel

theorem sldx_1_22 : sdqBatch false (sgoRows false) 323 391 = true := by
  decide +kernel

#print axioms sldx_1_21
#print axioms sldx_1_22

end FiveSeedForest
