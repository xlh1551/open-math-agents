import Monarda53A

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_08 : mmxBatch true 379 392 = true := by decide +kernel

theorem mnx_09 : mmxBatch true 393 521 = true := by decide +kernel

theorem mnx_10 : mmxBatch true 522 560 = true := by decide +kernel

theorem mnx_11 : mmxBatch true 561 714 = true := by decide +kernel

theorem mnx_12 : mmxBatch true 715 898 = true := by decide +kernel

theorem mnx_13 : mmxBatch true 899 1351 = true := by decide +kernel

theorem mnx_14 : mmxBatch true 1352 1858 = true := by decide +kernel

theorem mnx_15 : mmxBatch true 1859 2028 = true := by decide +kernel

#print axioms mnx_08
#print axioms mnx_09
#print axioms mnx_10
#print axioms mnx_11
#print axioms mnx_12
#print axioms mnx_13
#print axioms mnx_14
#print axioms mnx_15

end FiveSeedForest
