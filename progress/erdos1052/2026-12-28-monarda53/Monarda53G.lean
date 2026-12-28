import Monarda53F

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_48 : mmxBatch false 381 389 = true := by decide +kernel

theorem mnx_49 : mmxBatch false 390 391 = true := by decide +kernel

theorem mnx_50 : mmxBatch false 392 392 = true := by decide +kernel

theorem mnx_51 : mmxBatch false 393 393 = true := by decide +kernel

theorem mnx_52 : mmxBatch false 394 404 = true := by decide +kernel

theorem mnx_53 : mmxBatch false 405 417 = true := by decide +kernel

theorem mnx_54 : mmxBatch false 418 442 = true := by decide +kernel

theorem mnx_55 : mmxBatch false 443 521 = true := by decide +kernel

#print axioms mnx_48
#print axioms mnx_49
#print axioms mnx_50
#print axioms mnx_51
#print axioms mnx_52
#print axioms mnx_53
#print axioms mnx_54
#print axioms mnx_55

end FiveSeedForest
