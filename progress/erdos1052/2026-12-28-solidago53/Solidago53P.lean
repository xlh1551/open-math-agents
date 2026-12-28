import Solidago53O

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_14 : sdqBatch false (sgoRows false) 256 256 = true := by
  decide +kernel

theorem sldx_1_15 : sdqBatch false (sgoRows false) 257 266 = true := by
  decide +kernel

theorem sldx_1_16 : sdqBatch false (sgoRows false) 267 268 = true := by
  decide +kernel

#print axioms sldx_1_14
#print axioms sldx_1_15
#print axioms sldx_1_16

end FiveSeedForest
