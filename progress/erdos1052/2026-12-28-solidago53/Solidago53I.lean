import Solidago53H

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_13 : sdqBatch false (sgoRows false) 449 449 = true := by
  decide +kernel

theorem sldx_2_14 : sdqBatch false (sgoRows false) 450 450 = true := by
  decide +kernel

theorem sldx_2_15 : sdqBatch false (sgoRows false) 451 451 = true := by
  decide +kernel

theorem sldx_2_16 : sdqBatch false (sgoRows false) 452 452 = true := by
  decide +kernel

theorem sldx_2_17 : sdqBatch false (sgoRows false) 453 462 = true := by
  decide +kernel

theorem sldx_2_18 : sdqBatch false (sgoRows false) 463 463 = true := by
  decide +kernel

#print axioms sldx_2_13
#print axioms sldx_2_14
#print axioms sldx_2_15
#print axioms sldx_2_16
#print axioms sldx_2_17
#print axioms sldx_2_18

end FiveSeedForest
