import Trifolium53Rows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem trfA_same : stxCatalogue false (swxMasks false trfA.2) = nrxRows 22000 (nmxCatalogue false (swxMasks false trfA.2)) := by
  decide +kernel

def trfAPart (path : List Bool) : Bool := pnxPiece false trfA.1 (swxMasks false trfA.2) path

theorem trfA_join {path : List Bool}
    (skip : trfAPart (false::path) = true) (take : trfAPart (true::path) = true) :
    trfAPart path = true :=
  pnx_join (b := false) (h := trfA.1) (M := (swxMasks false trfA.2)) (path := path) skip take

theorem trfA_bin_00 :
    trfAPart [false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,false,false,true,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [true,true,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,false,true,true,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,true,true] = true ∧
    trfAPart [false,true,true,true,true] = true ∧
    trfAPart [false,true,true,true] = true ∧
    trfAPart [false,true,true] = true ∧
    trfAPart [false,true] = true ∧
    trfAPart [false] = true := by
  decide +kernel

#print axioms trfA_same
#print axioms trfA_join
#print axioms trfA_bin_00

end FiveSeedForest
