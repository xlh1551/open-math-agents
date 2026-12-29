import Vaccinium53Data

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vac_bare : vacScan vacRows 120000 2353 = true := by
  decide +kernel

#print axioms vac_bare

end FiveSeedForest
