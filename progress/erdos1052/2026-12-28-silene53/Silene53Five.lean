import Silene53Small

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

theorem sli_i : paeCheck paePlain 2 false sliI.1 sliI.2 = true := by
  decide +kernel

#print axioms sli_i

end FiveSeedForest
