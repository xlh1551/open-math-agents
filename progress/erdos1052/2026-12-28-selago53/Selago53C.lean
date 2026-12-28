import Selago53B

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_10 : sdqBatch true (sgoRows true) 216 225 = true := by
  decide +kernel

theorem sgo_11 : sdqBatch true (sgoRows true) 226 227 = true := by
  decide +kernel

theorem sgo_12 : sdqBatch true (sgoRows true) 228 239 = true := by
  decide +kernel

theorem sgo_13 : sdqBatch true (sgoRows true) 240 253 = true := by
  decide +kernel

#print axioms sgo_10
#print axioms sgo_11
#print axioms sgo_12
#print axioms sgo_13

end FiveSeedForest
