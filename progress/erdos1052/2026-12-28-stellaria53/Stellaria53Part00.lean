import Statice53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def stlrVector : ChvVector := (3,3,2,3,2)

theorem stlr_ready : sliReady (stlrVector,sgoHigh77) := by
  unfold sliReady
  decide +kernel

def stlrFinish : NglFinish := olvWrap false stlrVector (paeRun false pnxFermat 3 22000)

def stlrPart (path : List Bool) : Bool := pnxPart stlrFinish false stlrVector sgoHigh77 path

theorem stlr_join {path : List Bool}
    (skip : stlrPart (false::path) = true) (take : stlrPart (true::path) = true) :
    stlrPart path = true :=
  pnx_part (finish := stlrFinish) (b := false) (h := stlrVector) (M := sgoHigh77)
    (path := path) skip take

theorem stlr_bin_00 :
    stlrPart [false,true,false,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,false,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,false,true] = true ∧
    stlrPart [false,false,true,false,true] = true ∧
    stlrPart [false,false,true,false,true,false,true] = true ∧
    stlrPart [false,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false] = true ∧
    stlrPart [false,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [false,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,false,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true ∧
    stlrPart [true,true,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true,true,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true] = true := by
  decide +kernel

#print axioms stlr_ready
#print axioms stlr_join
#print axioms stlr_bin_00

end FiveSeedForest
