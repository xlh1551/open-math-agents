import Wisteria53Row04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r07 : wcrTest ([37, 43, 67, 127, 157, 211, 271, 607, 8191], 604262605384751044051, 590295810358705651712) = true := by
  decide +kernel

#print axioms wst_r07

end FiveSeedForest
