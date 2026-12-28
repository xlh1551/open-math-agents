import Tilia53Table

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxR_same : stxCatalogue true (swxMasks true tlxR.2) = nrxRows 22000 (nmxCatalogue true (swxMasks true tlxR.2)) := by
  decide +kernel

def tlxRPart (path : List Bool) : Bool := pnxPiece true tlxR.1 (swxMasks true tlxR.2) path

theorem tlxR_join {path : List Bool}
    (skip : tlxRPart (false::path) = true) (take : tlxRPart (true::path) = true) :
    tlxRPart path = true :=
  pnx_join (b := true) (h := tlxR.1) (M := (swxMasks true tlxR.2)) (path := path) skip take

theorem tlxR_bin_00 :
    tlxRPart [false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,false,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    tlxRPart [true,false,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true] = true := by
  decide +kernel

#print axioms tlxR_same
#print axioms tlxR_join
#print axioms tlxR_bin_00

end FiveSeedForest
