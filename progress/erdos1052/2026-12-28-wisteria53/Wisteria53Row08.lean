import Wisteria53Row06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem wst_r08 : wcrTest ([37, 43, 67, 127, 607, 1087, 8191], 73165082122533061, 72057594037927936) = true := by
  decide +kernel

#print axioms wst_r08

end FiveSeedForest
