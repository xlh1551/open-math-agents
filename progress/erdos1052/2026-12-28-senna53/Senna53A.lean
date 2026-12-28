import Selago53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem snn_00 : sdqBatch false (sgoRows false) 784 799 = true := by
  decide +kernel

theorem snn_01 : sdqBatch false (sgoRows false) 800 801 = true := by
  decide +kernel

theorem snn_02 : sdqBatch false (sgoRows false) 802 812 = true := by
  decide +kernel

theorem snn_03 : sdqBatch false (sgoRows false) 813 813 = true := by
  decide +kernel

theorem snn_04 : sdqBatch false (sgoRows false) 814 814 = true := by
  decide +kernel

#print axioms snn_00
#print axioms snn_01
#print axioms snn_02
#print axioms snn_03
#print axioms snn_04

end FiveSeedForest
