import Statice53Transfer

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem stx_unique75 : ∀ z ∈ sgoHighGroups, z.1 = sldxExcept → z.2 = sgoHigh75 := by
  decide +kernel

theorem stx_test75 : stxCheck paePlain 1 false sldxExcept sgoHigh75 = true := by
  decide +kernel

#print axioms stx_unique75
#print axioms stx_test75

end FiveSeedForest
