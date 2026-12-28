import Mimosa53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_00 : mmxBatch true 0 39 = true := by decide +kernel

theorem mnx_01 : mmxBatch true 40 65 = true := by decide +kernel

theorem mnx_02 : mmxBatch true 66 184 = true := by decide +kernel

theorem mnx_03 : mmxBatch true 185 200 = true := by decide +kernel

theorem mnx_04 : mmxBatch true 201 213 = true := by decide +kernel

theorem mnx_05 : mmxBatch true 214 236 = true := by decide +kernel

theorem mnx_06 : mmxBatch true 237 351 = true := by decide +kernel

theorem mnx_07 : mmxBatch true 352 378 = true := by decide +kernel

#print axioms mnx_00
#print axioms mnx_01
#print axioms mnx_02
#print axioms mnx_03
#print axioms mnx_04
#print axioms mnx_05
#print axioms mnx_06
#print axioms mnx_07

end FiveSeedForest
