import Senna53A

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_05 : sdqBatch false (sgoRows false) 815 816 = true := by
  decide +kernel

theorem snn_06 : sdqBatch false (sgoRows false) 817 826 = true := by
  decide +kernel

theorem snn_07 : sdqBatch false (sgoRows false) 827 828 = true := by
  decide +kernel

theorem snn_08 : sdqBatch false (sgoRows false) 829 840 = true := by
  decide +kernel

theorem snn_09 : sdqBatch false (sgoRows false) 841 841 = true := by
  decide +kernel

theorem snn_10 : sdqBatch false (sgoRows false) 842 842 = true := by
  decide +kernel

#print axioms snn_05
#print axioms snn_06
#print axioms snn_07
#print axioms snn_08
#print axioms snn_09
#print axioms snn_10

end FiveSeedForest
