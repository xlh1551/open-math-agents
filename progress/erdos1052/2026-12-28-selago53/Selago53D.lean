import Selago53C

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_14 : sdqBatch true (sgoRows true) 254 254 = true := by
  decide +kernel

theorem sgo_15 : sdqBatch true (sgoRows true) 255 255 = true := by
  decide +kernel

theorem sgo_16 : sdqBatch true (sgoRows true) 256 256 = true := by
  decide +kernel

#print axioms sgo_14
#print axioms sgo_15
#print axioms sgo_16

end FiveSeedForest
