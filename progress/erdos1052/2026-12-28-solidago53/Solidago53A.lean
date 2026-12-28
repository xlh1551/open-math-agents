import Silene53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_3_00 : sdqBatch false (sgoRows false) 588 602 = true := by
  decide +kernel

theorem sldx_3_01 : sdqBatch false (sgoRows false) 603 604 = true := by
  decide +kernel

theorem sldx_3_02 : sdqBatch false (sgoRows false) 605 606 = true := by
  decide +kernel

theorem sldx_3_03 : sdqBatch false (sgoRows false) 607 617 = true := by
  decide +kernel

theorem sldx_3_04 : sdqBatch false (sgoRows false) 618 618 = true := by
  decide +kernel

#print axioms sldx_3_00
#print axioms sldx_3_01
#print axioms sldx_3_02
#print axioms sldx_3_03
#print axioms sldx_3_04

end FiveSeedForest
