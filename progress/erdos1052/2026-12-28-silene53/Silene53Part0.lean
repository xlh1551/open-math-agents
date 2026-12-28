import Silene53Five

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 6200

def sliFinish : NglFinish := olvWrap false sliC.1 (paeRun false paePlain 2 22000)

def sliPart (path : List Bool) : Bool := pnxPart sliFinish false sliC.1 sliC.2 path

theorem sli_join {path : List Bool}
    (skip : sliPart (false::path) = true) (take : sliPart (true::path) = true) :
    sliPart path = true :=
  pnx_part (finish := sliFinish) (b := false) (h := sliC.1) (M := sliC.2)
    (path := path) skip take

theorem sli_bin_0 :
    sliPart [true,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,false,true,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false,true,true,true,true,true,true,true,true] = true ∧
    sliPart [false] = true ∧
    sliPart [false,true] = true := by
  decide +kernel

#print axioms sli_join
#print axioms sli_bin_0

end FiveSeedForest
