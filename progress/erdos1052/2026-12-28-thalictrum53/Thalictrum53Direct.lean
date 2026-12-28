import Thalictrum53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem thlA_test : paeCheck paePlain 3 false thlA.1 thlA.2 = true := by
  decide +kernel

theorem thlB_test : paeCheck paePlain 3 false thlB.1 thlB.2 = true := by
  decide +kernel

#print axioms thlA_test
#print axioms thlB_test

end FiveSeedForest
