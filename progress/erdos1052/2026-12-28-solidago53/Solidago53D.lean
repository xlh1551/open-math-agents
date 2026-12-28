import Solidago53C

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_3_13 : sdqBatch false (sgoRows false) 646 646 = true := by
  decide +kernel

theorem sldx_3_14 : sdqBatch false (sgoRows false) 647 658 = true := by
  decide +kernel

theorem sldx_3_15 : sdqBatch false (sgoRows false) 659 660 = true := by
  decide +kernel

theorem sldx_3_16 : sdqBatch false (sgoRows false) 661 672 = true := by
  decide +kernel

#print axioms sldx_3_13
#print axioms sldx_3_14
#print axioms sldx_3_15
#print axioms sldx_3_16

end FiveSeedForest
