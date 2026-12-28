import Thalictrum53Direct

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def thlCFinish : NglFinish := olvWrap false thlC.1 (paeRun false paePlain 3 22000)

def thlCPart (path : List Bool) : Bool := pnxPart thlCFinish false thlC.1 thlC.2 path

theorem thlC_join {path : List Bool}
    (skip : thlCPart (false::path) = true) (take : thlCPart (true::path) = true) :
    thlCPart path = true :=
  pnx_part (finish := thlCFinish) (b := false) (h := thlC.1) (M := thlC.2)
    (path := path) skip take

theorem thlC_bin_00 :
    thlCPart [true,true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false,true,true,true,true,true,true,true,true,true,true] = true ∧
    thlCPart [false] = true ∧
    thlCPart [false,true] = true ∧
    thlCPart [false,true,true] = true ∧
    thlCPart [false,true,true,true] = true := by
  decide +kernel

#print axioms thlC_join
#print axioms thlC_bin_00

end FiveSeedForest
