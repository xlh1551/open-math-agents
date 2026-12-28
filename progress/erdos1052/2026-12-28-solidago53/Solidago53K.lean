import Solidago53J

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_22 : sdqBatch false (sgoRows false) 477 478 = true := by
  decide +kernel

theorem sldx_2_23 : sdqBatch false (sgoRows false) 479 503 = true := by
  decide +kernel

theorem sldx_2_24 : sdqBatch false (sgoRows false) 504 587 = true := by
  decide +kernel

#print axioms sldx_2_22
#print axioms sldx_2_23
#print axioms sldx_2_24

end FiveSeedForest
