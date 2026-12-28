import Rosa53Root

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- Task 4004 closes case C. Only A can occur below 1214. -/
theorem rsa_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    nrxPrefix O 1214 = phxSetA ∧ 32 ≤ O.card ∧ phxPiece phxA ≠ true := by
  intro O
  rcases ptx_cases D large shape cost with a|c
  · exact a
  exact (c.2.2 psf13_t04004).elim

theorem rsa_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true :=
  (rsa_cases D large shape cost).2.2

/-- The first ten outside primes are fixed. In particular the pair
607 and 1213 is forced and neither 631 nor 1087 can occur. -/
theorem rsa_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    nrxPrefix O 1214 = {37,43,73,241,373,577,607,967,1153,1213} ∧
      32 ≤ O.card ∧ 607 ∈ O ∧ 1213 ∈ O ∧ 631 ∉ O ∧ 1087 ∉ O := by
  intro O
  obtain ⟨row,count,_⟩ := rsa_cases D large shape cost
  have inside (p : ℕ) (lt : p < 1214) : p ∈ O ↔ p ∈ phxSetA := by
    rw [←row]
    simp [O,nrxPrefix,lt]
  rw [inside 607 (by decide),inside 1213 (by decide),inside 631 (by decide),
    inside 1087 (by decide)]
  exact ⟨row,count,by decide,by decide,by decide,by decide⟩

#print axioms rsa_cases
#print axioms rsa_pending
#print axioms rsa_complete

end FiveSeedForest
