import Senna53C

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_16 : sdqBatch false (sgoRows false) 996 1009 = true := by
  decide +kernel

theorem snn_17 : sdqBatch false (sgoRows false) 1010 1011 = true := by
  decide +kernel

theorem snn_18 : sdqBatch false (sgoRows false) 1012 1022 = true := by
  decide +kernel

theorem snn_19 : sdqBatch false (sgoRows false) 1023 1023 = true := by
  decide +kernel

theorem snn_20 : sdqBatch false (sgoRows false) 1024 1025 = true := by
  decide +kernel

#print axioms snn_16
#print axioms snn_17
#print axioms snn_18
#print axioms snn_19
#print axioms snn_20

end FiveSeedForest
