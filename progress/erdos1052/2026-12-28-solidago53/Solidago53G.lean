import Solidago53F

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_05 : sdqBatch false (sgoRows false) 423 423 = true := by
  decide +kernel

theorem sldx_2_06 : sdqBatch false (sgoRows false) 424 424 = true := by
  decide +kernel

theorem sldx_2_07 : sdqBatch false (sgoRows false) 425 426 = true := by
  decide +kernel

#print axioms sldx_2_05
#print axioms sldx_2_06
#print axioms sldx_2_07

end FiveSeedForest
