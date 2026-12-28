import Spiraea53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def stx74 : ChvVector := (3,1,3,2,4)

theorem stx_ready74 : sliReady (stx74,sgoHigh74) := by
  unfold sliReady
  decide +kernel

def stxFinish : NglFinish := olvWrap false stx74 (paeRun false paePlain 2 22000)

def stxPart (path : List Bool) : Bool := pnxPart stxFinish false stx74 sgoHigh74 path

theorem stx_join {path : List Bool}
    (skip : stxPart (false::path) = true) (take : stxPart (true::path) = true) :
    stxPart path = true :=
  pnx_part (finish := stxFinish) (b := false) (h := stx74) (M := sgoHigh74)
    (path := path) skip take

theorem stx_bin_0 :
    stxPart [true,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,false,true,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,false,true,true,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false,true,false,true,true,true,true,true,true,true,true,true,true] = true ∧
    stxPart [false] = true ∧
    stxPart [false,true] = true ∧
    stxPart [false,true,true] = true ∧
    stxPart [false,true,true,true] = true ∧
    stxPart [false,true,true,true,true] = true ∧
    stxPart [false,true,true,true,true,true] = true := by
  decide +kernel

#print axioms stx_ready74
#print axioms stx_join
#print axioms stx_bin_0

end FiveSeedForest
