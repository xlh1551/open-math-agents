import Solidago53S

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_0_04 : sdqBatch false (sgoRows false) 39 45 = true := by
  decide +kernel

theorem sldx_0_05 : sdqBatch false (sgoRows false) 46 46 = true := by
  decide +kernel

theorem sldx_0_06 : sdqBatch false (sgoRows false) 47 47 = true := by
  decide +kernel

#print axioms sldx_0_04
#print axioms sldx_0_05
#print axioms sldx_0_06

end FiveSeedForest
