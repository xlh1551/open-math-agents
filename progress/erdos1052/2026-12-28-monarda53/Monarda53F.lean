import Monarda53E

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_40 : mmxBatch false 353 354 = true := by decide +kernel

theorem mnx_41 : mmxBatch false 355 364 = true := by decide +kernel

theorem mnx_42 : mmxBatch false 365 365 = true := by decide +kernel

theorem mnx_43 : mmxBatch false 366 366 = true := by decide +kernel

theorem mnx_44 : mmxBatch false 367 376 = true := by decide +kernel

theorem mnx_45 : mmxBatch false 377 378 = true := by decide +kernel

theorem mnx_46 : mmxBatch false 379 379 = true := by decide +kernel

theorem mnx_47 : mmxBatch false 380 380 = true := by decide +kernel

#print axioms mnx_40
#print axioms mnx_41
#print axioms mnx_42
#print axioms mnx_43
#print axioms mnx_44
#print axioms mnx_45
#print axioms mnx_46
#print axioms mnx_47

end FiveSeedForest
