import Oleander53Low

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000
set_option exponentiation.threshold 6200

theorem olx_g14 : ∀ z ∈ mmxHighGroups, z.1 = (0,5,2,1,4) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

theorem olx_g15 : ∀ z ∈ mmxHighGroups, z.1 = (0,7,1,2,2) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

theorem olx_g16 : ∀ z ∈ mmxHighGroups, z.1 = (0,7,2,2,1) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

theorem olx_g18 : ∀ z ∈ mmxHighGroups, z.1 = (1,2,3,4,2) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

theorem olx_g20 : ∀ z ∈ mmxHighGroups, z.1 = (1,3,2,2,4) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

theorem olx_g22 : ∀ z ∈ mmxHighGroups, z.1 = (2,1,2,3,4) →
    olvCheck false z.1 z.2 = true := by
  decide +kernel

#print axioms olx_g14
#print axioms olx_g15
#print axioms olx_g16
#print axioms olx_g18
#print axioms olx_g20
#print axioms olx_g22

end FiveSeedForest
