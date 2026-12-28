import Solidago53D

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_3_17 : sdqBatch false (sgoRows false) 673 673 = true := by
  decide +kernel

theorem sldx_3_18 : sdqBatch false (sgoRows false) 674 686 = true := by
  decide +kernel

theorem sldx_3_19 : sdqBatch false (sgoRows false) 687 783 = true := by
  decide +kernel

#print axioms sldx_3_17
#print axioms sldx_3_18
#print axioms sldx_3_19

end FiveSeedForest
