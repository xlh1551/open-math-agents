import Solidago53K

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem sldx_1_00 : sdqBatch false (sgoRows false) 196 211 = true := by
  decide +kernel

theorem sldx_1_01 : sdqBatch false (sgoRows false) 212 214 = true := by
  decide +kernel

theorem sldx_1_02 : sdqBatch false (sgoRows false) 215 224 = true := by
  decide +kernel

theorem sldx_1_03 : sdqBatch false (sgoRows false) 225 226 = true := by
  decide +kernel

theorem sldx_1_04 : sdqBatch false (sgoRows false) 227 227 = true := by
  decide +kernel

#print axioms sldx_1_00
#print axioms sldx_1_01
#print axioms sldx_1_02
#print axioms sldx_1_03
#print axioms sldx_1_04

end FiveSeedForest
