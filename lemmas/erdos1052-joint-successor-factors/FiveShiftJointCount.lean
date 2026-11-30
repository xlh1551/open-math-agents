import FiveShiftPacked41All
import FiveShiftPacked53All
import FiveShiftDivisorSize
namespace FiveOrderSeparation
open FiveNoFive FiveSuccessorPool FiveShiftPaths FermatSquarefree Finset
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- The bound counts distinct small ordinary successor primes across all the
eligible roots of a single hypothetical unitary perfect number. -/
theorem packed_successors {n : ℕ} {S T : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (covers : ∀q∈T,q.Prime ∧ q≠2 ∧ q≠11 ∧ q≤1000000000 ∧
      ∃p : ℕ,p.Prime ∧ p∣padicValNat 2 n ∧ (block p).Prime ∧ q∣block p+1) :
    T.card ≤ (if S={11,17,19,41,79} then 20 else 22) := by
  have hit (q : ℕ) (qm : q∈T) : q∣n := by
    obtain ⟨qp,n2,n11,_,p,pp,pa,pr,dv⟩:=covers q qm
    rcases successor_split D pp pa pr qp dv with eq|eq|⟨om,_⟩
    · exact (n2 eq).elim
    · exact (n11 eq).elim
    · exact Nat.dvd_of_mem_primeFactors (mem_filter.mp om).1
  rcases D.shape with eq|eq
  · simpa only [if_pos eq] using
      Packed41.packed_bound D eq hit (Branch41.branch_bound D eq big h13 covers).1
  · have other : S≠{11,17,19,41,79} := by rw [eq];decide
    simpa only [if_neg other] using
      Packed53.packed_bound D eq hit (Branch53.branch_bound D eq big h13 covers).1
end FiveOrderSeparation
#print axioms FiveOrderSeparation.packed_successors
