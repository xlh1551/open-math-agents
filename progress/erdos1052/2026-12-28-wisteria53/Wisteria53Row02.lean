import Wisteria53Row14

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r02 : wcrTest ([31, 53, 127, 157, 271, 1087, 2311, 3391], 75625369050996470729, 73786976294838206464) = true := by
  decide +kernel

#print axioms wst_r02

end FiveSeedForest
