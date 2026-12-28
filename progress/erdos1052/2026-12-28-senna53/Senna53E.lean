import Senna53D

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_21 : sdqBatch false (sgoRows false) 1026 1050 = true := by
  decide +kernel

theorem snn_22 : sdqBatch false (sgoRows false) 1051 1189 = true := by
  decide +kernel

theorem snn_23 : sdqBatch false (sgoRows false) 1190 1193 = true := by
  decide +kernel

theorem snn_24 : sdqBatch false (sgoRows false) 1194 1219 = true := by
  decide +kernel

#print axioms snn_21
#print axioms snn_22
#print axioms snn_23
#print axioms snn_24

end FiveSeedForest
