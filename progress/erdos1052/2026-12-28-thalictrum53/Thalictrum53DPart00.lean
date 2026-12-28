import Thalictrum53CPart03

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

def thlDFinish : NglFinish := olvWrap false thlD.1 (paeRun false paePlain 3 22000)

def thlDPart (path : List Bool) : Bool := pnxPart thlDFinish false thlD.1 thlD.2 path

theorem thlD_join {path : List Bool}
    (skip : thlDPart (false::path) = true) (take : thlDPart (true::path) = true) :
    thlDPart path = true :=
  pnx_part (finish := thlDFinish) (b := false) (h := thlD.1) (M := thlD.2)
    (path := path) skip take

theorem thlD_bin_00 :
    thlDPart [true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [false] = true ∧
    thlDPart [false,true] = true ∧
    thlDPart [false,true,true] = true ∧
    thlDPart [false,true,true,true] = true ∧
    thlDPart [false,true,true,true,true] = true ∧
    thlDPart [false,true,true,true,true,true] = true ∧
    thlDPart [false,true,true,true,true,true,true] = true ∧
    thlDPart [false,true,true,true,true,true,true,true] = true ∧
    thlDPart [true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    thlDPart [true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms thlD_join
#print axioms thlD_bin_00

end FiveSeedForest
