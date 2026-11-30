import FiveBinarySixExceptions
import FiveBinaryExceptionShapes
namespace FivePrimeComplements
open FiveNoFive FiveBothOrders FermatSquarefree Finset
theorem six_exception_shapes {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    let t:=exceptional (padicValNat 2 n)
    (t.card≤2 ∨ t∈admissibleTriples) ∧ t.card≤3 ∧ (7∣padicValNat 2 n → t.card≤1) := by
  intro t
  have absent : 746743∉t := by
    intro hm
    obtain ⟨mem,hi,comp,few⟩:=mem_filter.mp hm
    obtain ⟨pp,pa,_⟩:=Nat.mem_primeFactors.mp mem
    have h:=six_of_one_large D big h13 pp pa hi comp few
    exact (by decide : 746743∉sixExceptions) h
  have e : (exceptional (padicValNat 2 n)).erase 746743=exceptional (padicValNat 2 n) := erase_eq_of_notMem absent
  simpa only [e] using exceptional_shapes_except_first D big h13

theorem improved_weighted_loss {n b : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    (highOrderIndices b).card+FivePairPowers.pairWeight b+(compositeIndices b).card ≤
      (large (2^b+1).primeFactors billionThreshold).card+(if 7∣padicValNat 2 n then 1 else 3) := by
  obtain ⟨_,three,one⟩:=six_exception_shapes D big h13
  split_ifs with h
  · exact weighted_with_loss D big h13 ba (one h)
  · exact weighted_with_loss D big h13 ba three
end FivePrimeComplements
#print axioms FivePrimeComplements.six_exception_shapes
#print axioms FivePrimeComplements.improved_weighted_loss
