import Stellaria53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def stpaVector : ChvVector := (3,3,3,3,1)

theorem stpa_ready : sliReady (stpaVector,sgoHigh78) := by
  unfold sliReady
  decide +kernel

def stpaFinish : NglFinish := olvWrap false stpaVector (paeRun false paePlain 3 22000)

def stpaPart (path : List Bool) : Bool := pnxPart stpaFinish false stpaVector sgoHigh78 path

theorem stpa_join {path : List Bool}
    (skip : stpaPart (false::path) = true) (take : stpaPart (true::path) = true) :
    stpaPart path = true :=
  pnx_part (finish := stpaFinish) (b := false) (h := stpaVector) (M := sgoHigh78)
    (path := path) skip take

theorem stpa_bin_00 :
    stpaPart [true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,false,false,false,true,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [false,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true] = true ∧
    stpaPart [true,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,true,false,true,false,true,true] = true := by
  decide +kernel

#print axioms stpa_ready
#print axioms stpa_join
#print axioms stpa_bin_00

end FiveSeedForest
