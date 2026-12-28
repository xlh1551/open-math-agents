import Solidago53T

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_0_07 : sdqBatch false (sgoRows false) 48 58 = true := by
  decide +kernel

theorem sldx_0_08 : sdqBatch false (sgoRows false) 59 70 = true := by
  decide +kernel

theorem sldx_0_09 : sdqBatch false (sgoRows false) 71 73 = true := by
  decide +kernel

theorem sldx_0_10 : sdqBatch false (sgoRows false) 74 75 = true := by
  decide +kernel

#print axioms sldx_0_07
#print axioms sldx_0_08
#print axioms sldx_0_09
#print axioms sldx_0_10

end FiveSeedForest
