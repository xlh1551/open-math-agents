import Stipa53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def sccxVector : ChvVector := (3,3,4,1,2)

theorem sccx_ready : sliReady (sccxVector,sgoHigh79) := by
  unfold sliReady
  decide +kernel

def sccxFinish : NglFinish := olvWrap false sccxVector (paeRun false pnxFermat 5 22000)

def sccxPart (path : List Bool) : Bool := pnxPart sccxFinish false sccxVector sgoHigh79 path

theorem sccx_join {path : List Bool}
    (skip : sccxPart (false::path) = true) (take : sccxPart (true::path) = true) :
    sccxPart path = true :=
  pnx_part (finish := sccxFinish) (b := false) (h := sccxVector) (M := sgoHigh79)
    (path := path) skip take

theorem sccx_bin_00 :
    sccxPart [false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [false,false,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [false,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [false,true,true,false,false,true,false,true,true,false,false,true,true,false,false,false] = true ∧
    sccxPart [true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,false,false,false] = true := by
  decide +kernel

#print axioms sccx_ready
#print axioms sccx_join
#print axioms sccx_bin_00

end FiveSeedForest
