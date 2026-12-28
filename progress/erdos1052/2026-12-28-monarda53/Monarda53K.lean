import Monarda53J

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_80 : mmxBatch false 899 1039 = true := by decide +kernel

theorem mnx_81 : mmxBatch false 1040 1055 = true := by decide +kernel

theorem mnx_82 : mmxBatch false 1056 1366 = true := by decide +kernel

theorem mnx_83 : mmxBatch false 1367 1858 = true := by decide +kernel

theorem mnx_84 : mmxBatch false 1859 2028 = true := by decide +kernel

#print axioms mnx_80
#print axioms mnx_81
#print axioms mnx_82
#print axioms mnx_83
#print axioms mnx_84

end FiveSeedForest
