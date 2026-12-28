import Tilia53RPart06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxS_same : stxCatalogue true (swxMasks true tlxS.2) = nrxRows 22000 (nmxCatalogue true (swxMasks true tlxS.2)) := by
  decide +kernel

def tlxSPart (path : List Bool) : Bool := pnxPiece true tlxS.1 (swxMasks true tlxS.2) path

theorem tlxS_join {path : List Bool}
    (skip : tlxSPart (false::path) = true) (take : tlxSPart (true::path) = true) :
    tlxSPart path = true :=
  pnx_join (b := true) (h := tlxS.1) (M := (swxMasks true tlxS.2)) (path := path) skip take

theorem tlxS_bin_00 :
    tlxSPart [false,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,true,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [true,true,false,false,false,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true,true] = true ∧
    tlxSPart [false,true,true,true] = true ∧
    tlxSPart [false,true,true] = true := by
  decide +kernel

#print axioms tlxS_same
#print axioms tlxS_join
#print axioms tlxS_bin_00

end FiveSeedForest
