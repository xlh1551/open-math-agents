import Monarda53H

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

theorem mnx_64 : mmxBatch false 561 561 = true := by decide +kernel

theorem mnx_65 : mmxBatch false 562 572 = true := by decide +kernel

theorem mnx_66 : mmxBatch false 573 574 = true := by decide +kernel

theorem mnx_67 : mmxBatch false 575 677 = true := by decide +kernel

theorem mnx_68 : mmxBatch false 678 690 = true := by decide +kernel

theorem mnx_69 : mmxBatch false 691 702 = true := by decide +kernel

theorem mnx_70 : mmxBatch false 703 705 = true := by decide +kernel

theorem mnx_71 : mmxBatch false 706 715 = true := by decide +kernel

#print axioms mnx_64
#print axioms mnx_65
#print axioms mnx_66
#print axioms mnx_67
#print axioms mnx_68
#print axioms mnx_69
#print axioms mnx_70
#print axioms mnx_71

end FiveSeedForest
