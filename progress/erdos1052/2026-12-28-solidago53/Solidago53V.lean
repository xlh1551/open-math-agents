import Solidago53U

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_0_11 : sdqBatch false (sgoRows false) 76 85 = true := by
  decide +kernel

theorem sldx_0_12 : sdqBatch false (sgoRows false) 86 87 = true := by
  decide +kernel

theorem sldx_0_13 : sdqBatch false (sgoRows false) 88 99 = true := by
  decide +kernel

theorem sldx_0_14 : sdqBatch false (sgoRows false) 100 195 = true := by
  decide +kernel

#print axioms sldx_0_11
#print axioms sldx_0_12
#print axioms sldx_0_13
#print axioms sldx_0_14

end FiveSeedForest
