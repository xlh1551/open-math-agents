import Monarda53C

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_24 : mmxBatch false 95 176 = true := by decide +kernel

theorem mnx_25 : mmxBatch false 177 185 = true := by decide +kernel

theorem mnx_26 : mmxBatch false 186 196 = true := by decide +kernel

theorem mnx_27 : mmxBatch false 197 198 = true := by decide +kernel

theorem mnx_28 : mmxBatch false 199 200 = true := by decide +kernel

theorem mnx_29 : mmxBatch false 201 209 = true := by decide +kernel

theorem mnx_30 : mmxBatch false 210 210 = true := by decide +kernel

theorem mnx_31 : mmxBatch false 211 212 = true := by decide +kernel

#print axioms mnx_24
#print axioms mnx_25
#print axioms mnx_26
#print axioms mnx_27
#print axioms mnx_28
#print axioms mnx_29
#print axioms mnx_30
#print axioms mnx_31

end FiveSeedForest
