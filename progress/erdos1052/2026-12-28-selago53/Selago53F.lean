import Selago53E

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sgo_21 : sdqBatch true (sgoRows true) 434 447 = true := by
  decide +kernel

theorem sgo_22 : sdqBatch true (sgoRows true) 448 464 = true := by
  decide +kernel

theorem sgo_23 : sdqBatch true (sgoRows true) 465 590 = true := by
  decide +kernel

theorem sgo_24 : sdqBatch true (sgoRows true) 591 631 = true := by
  decide +kernel

#print axioms sgo_21
#print axioms sgo_22
#print axioms sgo_23
#print axioms sgo_24

end FiveSeedForest
