import Olive53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 6200

theorem olx_g07 : ∀ z ∈ mmxLowGroups, z.1 = (1,2,6,2,1) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

theorem olx_g10 : ∀ z ∈ mmxLowGroups, z.1 = (1,5,2,3,1) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

#print axioms olx_g07
#print axioms olx_g10

end FiveSeedForest
