import Vaccinium53Bare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vac_bareb : vacScan vacRows 159000000 1000003 = true := by
  decide +kernel

#print axioms vac_bareb

end FiveSeedForest
