import Solidago53B

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_3_09 : sdqBatch false (sgoRows false) 633 633 = true := by
  decide +kernel

theorem sldx_3_10 : sdqBatch false (sgoRows false) 634 634 = true := by
  decide +kernel

theorem sldx_3_11 : sdqBatch false (sgoRows false) 635 635 = true := by
  decide +kernel

theorem sldx_3_12 : sdqBatch false (sgoRows false) 636 645 = true := by
  decide +kernel

#print axioms sldx_3_09
#print axioms sldx_3_10
#print axioms sldx_3_11
#print axioms sldx_3_12

end FiveSeedForest
