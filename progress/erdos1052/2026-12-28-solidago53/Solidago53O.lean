import Solidago53N

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_13 : sdqBatch false (sgoRows false) 255 255 = true := by
  decide +kernel

#print axioms sldx_1_13

end FiveSeedForest
