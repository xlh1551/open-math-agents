import Scilla53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S : Finset ℕ}

/-- The last path decision alone excludes cost twelve at support 53. -/
theorem scl_path (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    False :=
  (scb_cases D large shape cost).2 psf13_t02084

/-- Alternatively join all the way to the root. The result then uses
only the original reduction to the empty path and the root decision. -/
theorem scl_root (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) : oddCost S (sourceForest n S 2) ≠ 12 :=
  fun cost => pst_pending D large shape cost psf13_t04026

/-- Neither admissible support permits cost twelve. -/
theorem scl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    oddCost S (sourceForest n S 2) ≠ 12 := by
  rcases D.shape with h|h
  · have bound := kyr_complete D large h
    omega
  exact scl_root D large h

#print axioms scl_path
#print axioms scl_root
#print axioms scl_complete

end FiveSeedForest
