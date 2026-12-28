import Senna53E

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_25 : sdqBatch false (sgoRows false) 1220 1234 = true := by
  decide +kernel

theorem snn_26 : sdqBatch false (sgoRows false) 1235 1400 = true := by
  decide +kernel

theorem snn_27 : sdqBatch false (sgoRows false) 1401 1581 = true := by
  decide +kernel

theorem snn_28 : sdqBatch false (sgoRows false) 1582 1941 = true := by
  decide +kernel

theorem snn_29 : sdqBatch false (sgoRows false) 1942 2301 = true := by
  decide +kernel

theorem snn_30 : sdqBatch false (sgoRows false) 2302 2548 = true := by
  decide +kernel

#print axioms snn_25
#print axioms snn_26
#print axioms snn_27
#print axioms snn_28
#print axioms snn_29
#print axioms snn_30

end FiveSeedForest
