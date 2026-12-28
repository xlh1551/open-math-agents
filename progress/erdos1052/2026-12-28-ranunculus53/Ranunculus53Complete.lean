import Ranunculus53Root
import Ranunculus53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- Closing task 3237 leaves just two possible prefixes. In the
second one the eighteen recorded outside primes require at least
eighteen further outside primes. -/
theorem rnc_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214 = phxSetA ∧ 32 ≤ O.card ∧ phxPiece phxA ≠ true) ∨
      (nrxPrefix O 4663 = qncSetE ∧ 36 ≤ O.card ∧ phxPiece qncE ≠ true) := by
  intro O
  rcases qnc_cases D large shape cost with a|d|e
  · exact Or.inl ⟨a.1,(ptx_complete D large shape cost).1,a.2⟩
  · exact (d.2 psf13_t03237).elim
  exact Or.inr ⟨e.1,rnc_count D large shape cost e.1,e.2⟩

theorem rnc_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true ∨ phxPiece qncE ≠ true := by
  rcases rnc_cases D large shape cost with a|e
  · exact Or.inl a.2.2
  exact Or.inr e.2.2

/-- With 631 outside, both 3343 and 3391 are excluded and nine
additional primes above 1214 are forced. -/
theorem rnc_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    631 ∈ O → nrxPrefix O 4663 = qncSetE ∧ 36 ≤ O.card ∧
      3343 ∉ O ∧ 3391 ∉ O ∧ {1291,1801,1933,2311,2887,3001,4027,4597,4621} ⊆ O ∧
      phxPiece qncE ≠ true := by
  intro O known
  rcases rnc_cases D large shape cost with a|e
  · have small : 631 ∈ nrxPrefix O 1214 := mem_filter.mpr ⟨known,by decide⟩
    rw [a.1] at small
    exact ((by decide : 631 ∉ phxSetA) small).elim
  have inc : qncSetE ⊆ O := e.1 ▸ (show nrxPrefix O 4663 ⊆ O from filter_subset _ _)
  have miss (p : ℕ) (lt : p < 4663) (out : p ∉ qncSetE) : p ∉ O := by
    intro pm
    have small : p ∈ nrxPrefix O 4663 := mem_filter.mpr ⟨pm,lt⟩
    rw [e.1] at small
    exact out small
  exact ⟨e.1,e.2.1,miss 3343 (by decide) (by decide),miss 3391 (by decide) (by decide),
    Subset.trans (by decide) inc,e.2.2⟩

#print axioms rnc_cases
#print axioms rnc_pending
#print axioms rnc_complete

end FiveSeedForest
