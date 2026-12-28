import Solidago53R

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_0_00 : sdqBatch false (sgoRows false) 0 17 = true := by
  decide +kernel

theorem sldx_0_01 : sdqBatch false (sgoRows false) 18 29 = true := by
  decide +kernel

theorem sldx_0_02 : sdqBatch false (sgoRows false) 30 32 = true := by
  decide +kernel

theorem sldx_0_03 : sdqBatch false (sgoRows false) 33 38 = true := by
  decide +kernel

#print axioms sldx_0_00
#print axioms sldx_0_01
#print axioms sldx_0_02
#print axioms sldx_0_03

end FiveSeedForest
