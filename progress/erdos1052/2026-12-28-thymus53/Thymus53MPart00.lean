import Thymus53Run6

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmxM_same : stxCatalogue false (swxMasks false tmxM.2) = nrxRows 22000 (nmxCatalogue false (swxMasks false tmxM.2)) := by
  decide +kernel

def tmxMPart (path : List Bool) : Bool := pnxPiece false tmxM.1 (swxMasks false tmxM.2) path

theorem tmxM_join {path : List Bool}
    (skip : tmxMPart (false::path) = true) (take : tmxMPart (true::path) = true) :
    tmxMPart path = true :=
  pnx_join (b := false) (h := tmxM.1) (M := (swxMasks false tmxM.2)) (path := path) skip take

theorem tmxM_bin_00 :
    tmxMPart [true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true,true] = true ∧
    tmxMPart [false,true,true,true] = true ∧
    tmxMPart [false,true,true] = true ∧
    tmxMPart [false,true] = true ∧
    tmxMPart [false] = true := by
  decide +kernel

#print axioms tmxM_same
#print axioms tmxM_join
#print axioms tmxM_bin_00

end FiveSeedForest
