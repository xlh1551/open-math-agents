import Monarda53D

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_32 : mmxBatch false 213 222 = true := by decide +kernel

theorem mnx_33 : mmxBatch false 223 224 = true := by decide +kernel

theorem mnx_34 : mmxBatch false 225 235 = true := by decide +kernel

theorem mnx_35 : mmxBatch false 236 236 = true := by decide +kernel

theorem mnx_36 : mmxBatch false 237 238 = true := by decide +kernel

theorem mnx_37 : mmxBatch false 239 260 = true := by decide +kernel

theorem mnx_38 : mmxBatch false 261 340 = true := by decide +kernel

theorem mnx_39 : mmxBatch false 341 352 = true := by decide +kernel

#print axioms mnx_32
#print axioms mnx_33
#print axioms mnx_34
#print axioms mnx_35
#print axioms mnx_36
#print axioms mnx_37
#print axioms mnx_38
#print axioms mnx_39

end FiveSeedForest
