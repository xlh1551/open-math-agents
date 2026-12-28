import Protea53M006
import Protea53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 6200

variable {n : ℕ} {S : Finset ℕ}

/-- The middle of the three exact prefixes is impossible. -/
theorem ptx_no_b (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214 = phxSetA ∧ phxPiece phxA ≠ true) ∨
      (nrxPrefix O 1214 = phxSetC ∧ phxPiece phxC ≠ true) := by
  intro O
  have done : phxPiece phxB = true := psf13_t03021
  rcases phx_complete D large shape cost with a|b|c
  · exact Or.inl a
  · exact (b.2 done).elim
  exact Or.inr c

theorem ptx_cases (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    (nrxPrefix O 1214 = phxSetA ∧ 32 ≤ O.card ∧ phxPiece phxA ≠ true) ∨
      (nrxPrefix O 1214 = phxSetC ∧ 34 ≤ O.card ∧ phxPiece phxC ≠ true) := by
  intro O
  rcases ptx_no_b D large shape cost with a|c
  · have row : (nrxPrefix O 1214,0) ∈ [(phxSetA,0),(phxSetC,3)] := by
      rw [a.1]
      exact List.mem_cons_self ..
    have count : (nrxPrefix O 1214).card + 22 + 0 ≤ O.card :=
      ptx_count D large shape cost row
    rw [a.1, show phxSetA.card + 22 + 0 = 32 by decide] at count
    exact Or.inl ⟨a.1,count,a.2⟩
  have row : (nrxPrefix O 1214,3) ∈ [(phxSetA,0),(phxSetC,3)] := by
    rw [c.1]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have count : (nrxPrefix O 1214).card + 22 + 3 ≤ O.card :=
    ptx_count D large shape cost row
  rw [c.1, show phxSetC.card + 22 + 3 = 34 by decide] at count
  exact Or.inr ⟨c.1,count,c.2⟩

theorem ptx_pending (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    phxPiece phxA ≠ true ∨ phxPiece phxC ≠ true := by
  rcases ptx_no_b D large shape cost with a|c
  · exact Or.inl a.2
  exact Or.inr c.2

/-- At least 32 ordinary outside primes are needed. Of 607 and 631
exactly one occurs outside, and 1213 goes with 607. -/
theorem ptx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12) :
    let O := kdnOutside n S false
    32 ≤ O.card ∧ 1087 ∉ O ∧ (607 ∈ O ↔ 1213 ∈ O) ∧ (607 ∈ O ↔ 631 ∉ O) ∧
      (631 ∈ O → 34 ≤ O.card) := by
  intro O
  have inside (p : ℕ) (lt : p < 1214) : p ∈ O ↔ p ∈ nrxPrefix O 1214 := by
    simp [nrxPrefix,lt]
  rw [inside 1087 (by decide), inside 607 (by decide), inside 1213 (by decide),
    inside 631 (by decide)]
  rcases ptx_cases D large shape cost with a|c
  · rw [a.1]
    exact ⟨a.2.1,by decide,by decide,by decide,
      fun hit => ((by decide : 631 ∉ phxSetA) hit).elim⟩
  rw [c.1]
  exact ⟨(by decide : 32 ≤ 34).trans c.2.1,by decide,by decide,by decide,fun _ => c.2.1⟩

#print axioms ptx_no_b
#print axioms ptx_cases
#print axioms ptx_pending
#print axioms ptx_complete

end FiveSeedForest
