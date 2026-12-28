import Monarda53B

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_16 : mmxBatch false 0 17 = true := by decide +kernel

theorem mnx_17 : mmxBatch false 18 28 = true := by decide +kernel

theorem mnx_18 : mmxBatch false 29 39 = true := by decide +kernel

theorem mnx_19 : mmxBatch false 40 44 = true := by decide +kernel

theorem mnx_20 : mmxBatch false 45 54 = true := by decide +kernel

theorem mnx_21 : mmxBatch false 55 57 = true := by decide +kernel

theorem mnx_22 : mmxBatch false 58 78 = true := by decide +kernel

theorem mnx_23 : mmxBatch false 79 94 = true := by decide +kernel

#print axioms mnx_16
#print axioms mnx_17
#print axioms mnx_18
#print axioms mnx_19
#print axioms mnx_20
#print axioms mnx_21
#print axioms mnx_22
#print axioms mnx_23

end FiveSeedForest
