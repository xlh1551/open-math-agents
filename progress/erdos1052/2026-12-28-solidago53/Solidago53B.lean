import Solidago53A

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_3_05 : sdqBatch false (sgoRows false) 619 620 = true := by
  decide +kernel

theorem sldx_3_06 : sdqBatch false (sgoRows false) 621 630 = true := by
  decide +kernel

theorem sldx_3_07 : sdqBatch false (sgoRows false) 631 631 = true := by
  decide +kernel

theorem sldx_3_08 : sdqBatch false (sgoRows false) 632 632 = true := by
  decide +kernel

#print axioms sldx_3_05
#print axioms sldx_3_06
#print axioms sldx_3_07
#print axioms sldx_3_08

end FiveSeedForest
