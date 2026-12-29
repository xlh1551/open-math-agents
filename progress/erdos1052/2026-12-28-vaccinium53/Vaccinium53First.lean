import Vaccinium53Bareb

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem vac_first : vacScan vacRows (159000000 * vac31.2.1) (1000003 * vac31.2.2) = true := by
  decide +kernel

#print axioms vac_first

end FiveSeedForest
