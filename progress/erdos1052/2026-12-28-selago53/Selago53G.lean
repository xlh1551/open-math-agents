import Selago53F

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_25 : sdqBatch true (sgoRows true) 632 646 = true := by
  decide +kernel

theorem sgo_26 : sdqBatch true (sgoRows true) 647 803 = true := by
  decide +kernel

theorem sgo_27 : sdqBatch true (sgoRows true) 804 855 = true := by
  decide +kernel

theorem sgo_28 : sdqBatch true (sgoRows true) 856 1064 = true := by
  decide +kernel

theorem sgo_29 : sdqBatch true (sgoRows true) 1065 1364 = true := by
  decide +kernel

theorem sgo_30 : sdqBatch true (sgoRows true) 1365 1700 = true := by
  decide +kernel

theorem sgo_31 : sdqBatch true (sgoRows true) 1701 2100 = true := by
  decide +kernel

theorem sgo_32 : sdqBatch true (sgoRows true) 2101 2548 = true := by
  decide +kernel

#print axioms sgo_25
#print axioms sgo_26
#print axioms sgo_27
#print axioms sgo_28
#print axioms sgo_29
#print axioms sgo_30
#print axioms sgo_31
#print axioms sgo_32

end FiveSeedForest
