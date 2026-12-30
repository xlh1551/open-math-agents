import Xylosma53Block06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem xyl_test : xntTest 22 = true := xyl_block06

#print axioms xyl_test

end FiveSeedForest
