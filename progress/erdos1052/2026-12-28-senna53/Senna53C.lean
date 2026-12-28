import Senna53B

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_11 : sdqBatch false (sgoRows false) 843 843 = true := by
  decide +kernel

theorem snn_12 : sdqBatch false (sgoRows false) 844 854 = true := by
  decide +kernel

theorem snn_13 : sdqBatch false (sgoRows false) 855 855 = true := by
  decide +kernel

theorem snn_14 : sdqBatch false (sgoRows false) 856 896 = true := by
  decide +kernel

theorem snn_15 : sdqBatch false (sgoRows false) 897 995 = true := by
  decide +kernel

#print axioms snn_11
#print axioms snn_12
#print axioms snn_13
#print axioms snn_14
#print axioms snn_15

end FiveSeedForest
