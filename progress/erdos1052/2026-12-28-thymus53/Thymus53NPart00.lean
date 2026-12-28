import Thymus53MPart02

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tmxN_same : stxCatalogue false (swxMasks false tmxN.2) = nrxRows 22000 (nmxCatalogue false (swxMasks false tmxN.2)) := by
  decide +kernel

def tmxNPart (path : List Bool) : Bool := pnxPiece false tmxN.1 (swxMasks false tmxN.2) path

theorem tmxN_join {path : List Bool}
    (skip : tmxNPart (false::path) = true) (take : tmxNPart (true::path) = true) :
    tmxNPart path = true :=
  pnx_join (b := false) (h := tmxN.1) (M := (swxMasks false tmxN.2)) (path := path) skip take

theorem tmxN_bin_00 :
    tmxNPart [true,true,false,true,false,false,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,false,false,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,true] = true ∧
    tmxNPart [false,true,true,false,true,true,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [false,true,true,false,true,false,true,true,true] = true ∧
    tmxNPart [true,true,false,true,true,true] = true := by
  decide +kernel

#print axioms tmxN_same
#print axioms tmxN_join
#print axioms tmxN_bin_00

end FiveSeedForest
