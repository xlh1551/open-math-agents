import Thalictrum53CPart00

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem thlC_bin_01 :
    thlCPart [false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [true,true,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms thlC_bin_01

end FiveSeedForest
