import Selago53D

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_17 : sdqBatch true (sgoRows true) 257 268 = true := by
  decide +kernel

theorem sgo_18 : sdqBatch true (sgoRows true) 269 296 = true := by
  decide +kernel

theorem sgo_19 : sdqBatch true (sgoRows true) 297 413 = true := by
  decide +kernel

theorem sgo_20 : sdqBatch true (sgoRows true) 414 433 = true := by
  decide +kernel

#print axioms sgo_17
#print axioms sgo_18
#print axioms sgo_19
#print axioms sgo_20

end FiveSeedForest
