import Santolina53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- The subtree ending at 1520 includes 1283. Only the prefix
skipping 4663 remains below 6277. -/
theorem stl_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    nrxPrefix (kdnOutside n S false) 6277 = sgnSet ∧ phxPiece sgnJ ≠ true := by
  rcases sgn_cases D large shape cost with i|j
  · exact (i.2 psf13_t01283).elim
  exact j

theorem stl_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece sgnJ ≠ true := (stl_cases D large shape cost).2

theorem stl_lower (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    ∀ q ∈ kdnOutside n S false \ sgnSet, 6277 ≤ q := by
  rw [←(stl_cases D large shape cost).1]
  exact nrx_lower _ _

theorem stl_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    let P := O \ sgnSet
    nrxPrefix O 6277 = sgnSet ∧ 5323 ∈ O ∧ 4663 ∉ O ∧
      37 ≤ O.card ∧ O.card ≤ 42 ∧ 19 ≤ P.card ∧ P.card ≤ 24 ∧ phxPiece sgnJ ≠ true := by
  intro O P
  have row : nrxPrefix O 6277 = sgnSet := (stl_cases D large shape cost).1
  obtain ⟨hit,many,cap,rest⟩ := sgn_complete D large shape cost
  rcases rest with i|j
  · exact (i.2.2.2.2.2 psf13_t01283).elim
  obtain ⟨eq,miss,left,right,pending⟩ := j
  rw [eq] at left right
  exact ⟨row,hit,miss,many,cap,left,right,pending⟩

#print axioms stl_cases
#print axioms stl_pending
#print axioms stl_lower
#print axioms stl_complete

end FiveSeedForest
