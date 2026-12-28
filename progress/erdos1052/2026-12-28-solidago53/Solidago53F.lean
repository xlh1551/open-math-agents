import Solidago53E

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_2_00 : sdqBatch false (sgoRows false) 392 406 = true := by
  decide +kernel

theorem sldx_2_01 : sdqBatch false (sgoRows false) 407 409 = true := by
  decide +kernel

theorem sldx_2_02 : sdqBatch false (sgoRows false) 410 420 = true := by
  decide +kernel

theorem sldx_2_03 : sdqBatch false (sgoRows false) 421 421 = true := by
  decide +kernel

theorem sldx_2_04 : sdqBatch false (sgoRows false) 422 422 = true := by
  decide +kernel

#print axioms sldx_2_00
#print axioms sldx_2_01
#print axioms sldx_2_02
#print axioms sldx_2_03
#print axioms sldx_2_04

end FiveSeedForest
