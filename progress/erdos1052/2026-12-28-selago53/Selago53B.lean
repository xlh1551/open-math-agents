import Selago53A

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_05 : sdqBatch true (sgoRows true) 47 57 = true := by
  decide +kernel

theorem sgo_06 : sdqBatch true (sgoRows true) 58 83 = true := by
  decide +kernel

theorem sgo_07 : sdqBatch true (sgoRows true) 84 87 = true := by
  decide +kernel

theorem sgo_08 : sdqBatch true (sgoRows true) 88 98 = true := by
  decide +kernel

theorem sgo_09 : sdqBatch true (sgoRows true) 99 215 = true := by
  decide +kernel

#print axioms sgo_05
#print axioms sgo_06
#print axioms sgo_07
#print axioms sgo_08
#print axioms sgo_09

end FiveSeedForest
