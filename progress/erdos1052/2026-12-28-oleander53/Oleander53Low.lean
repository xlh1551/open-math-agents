import Oleander53Pilot

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 6200

theorem olx_g02 : ∀ z ∈ mmxLowGroups, z.1 = (0,2,4,2,4) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

theorem olx_g04 : ∀ z ∈ mmxLowGroups, z.1 = (0,3,1,2,6) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

theorem olx_g06 : ∀ z ∈ mmxLowGroups, z.1 = (1,2,3,4,2) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

theorem olx_g11 : ∀ z ∈ mmxLowGroups, z.1 = (2,4,2,2,2) →
    olvCheck true z.1 z.2 = true := by
  decide +kernel

#print axioms olx_g02
#print axioms olx_g04
#print axioms olx_g06
#print axioms olx_g11

end FiveSeedForest
