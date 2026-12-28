import Solidago53G

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_08 : sdqBatch false (sgoRows false) 427 434 = true := by
  decide +kernel

theorem sldx_2_09 : sdqBatch false (sgoRows false) 435 435 = true := by
  decide +kernel

theorem sldx_2_10 : sdqBatch false (sgoRows false) 436 436 = true := by
  decide +kernel

theorem sldx_2_11 : sdqBatch false (sgoRows false) 437 437 = true := by
  decide +kernel

theorem sldx_2_12 : sdqBatch false (sgoRows false) 438 448 = true := by
  decide +kernel

#print axioms sldx_2_08
#print axioms sldx_2_09
#print axioms sldx_2_10
#print axioms sldx_2_11
#print axioms sldx_2_12

end FiveSeedForest
