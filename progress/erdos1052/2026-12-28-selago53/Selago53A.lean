import Selago53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_00 : sdqBatch true (sgoRows true) 0 17 = true := by
  decide +kernel

theorem sgo_01 : sdqBatch true (sgoRows true) 18 29 = true := by
  decide +kernel

theorem sgo_02 : sdqBatch true (sgoRows true) 30 44 = true := by
  decide +kernel

theorem sgo_03 : sdqBatch true (sgoRows true) 45 45 = true := by
  decide +kernel

theorem sgo_04 : sdqBatch true (sgoRows true) 46 46 = true := by
  decide +kernel

#print axioms sgo_00
#print axioms sgo_01
#print axioms sgo_02
#print axioms sgo_03
#print axioms sgo_04

end FiveSeedForest
