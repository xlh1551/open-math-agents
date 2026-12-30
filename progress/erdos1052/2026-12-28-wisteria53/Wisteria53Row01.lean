import Wisteria53Row08

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r01 : wcrTest ([7, 17, 31, 43, 157, 8191], 611976779547, 549755813888) = true := by
  decide +kernel

#print axioms wst_r01

end FiveSeedForest
