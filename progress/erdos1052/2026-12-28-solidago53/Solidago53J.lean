import Solidago53I

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_19 : sdqBatch false (sgoRows false) 464 464 = true := by
  decide +kernel

theorem sldx_2_20 : sdqBatch false (sgoRows false) 465 465 = true := by
  decide +kernel

theorem sldx_2_21 : sdqBatch false (sgoRows false) 466 476 = true := by
  decide +kernel

#print axioms sldx_2_19
#print axioms sldx_2_20
#print axioms sldx_2_21

end FiveSeedForest
