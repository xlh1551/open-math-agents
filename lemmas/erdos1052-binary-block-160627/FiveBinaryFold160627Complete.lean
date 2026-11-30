import FiveBinaryFold160627Rank
import FiveBinaryFold160627Trace
namespace FiveBinaryFold160627
open FiveNoFive FiveBothOrders FivePrimeComplementRule FermatSquarefree Finset
theorem composite : ¬candidate.Prime := FiveBinaryFold.cofactor_composite_nat
    (p:=160627) (q:=963763) (R:=candidate) (y:=r160627) denominator
  (by decide : 2≤160627) whole_trace residue_disagrees
theorem two_large {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n)
    (pa : 160627∣padicValNat 2 n) : 2≤(large (block 160627).primeFactors billionThreshold).card :=
  two_large_of_trace whole_trace D big h13 pa
end FiveBinaryFold160627
#print axioms FiveBinaryFold160627.composite
#print axioms FiveBinaryFold160627.two_large
