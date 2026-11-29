import FivePacking41Bound
import FivePacking53Bound
import FiveParentActual
namespace FiveBinaryPacking
open FiveParentCatalog FiveNoFive FiveBothOrders Finset
theorem twenty_three_of_rows {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ba : b∣padicValNat 2 n)
    (rows : HasRows b) : (smallBinary b).card≤23 := by
  have all (q : ℕ) (qm : q∈smallBinary b) : Hit n q :=
    (Nat.dvd_of_mem_primeFactors (mem_filter.mp qm).1).trans (binary_lift D ba)
  rcases D.shape with s|s
  · apply bound41 D (smallBinary b) all
    intro q qm
    obtain ⟨d,m,_,qn⟩ := original_rows D ba rows qm
    exact ⟨d,filter41 D s big h13 m qn⟩
  · apply bound53 D (smallBinary b) all
    intro q qm
    obtain ⟨d,m,_,qn⟩ := original_rows D ba rows qm
    exact ⟨d,filter53 D s big h13 m qn⟩
end FiveBinaryPacking
#print axioms FiveBinaryPacking.twenty_three_of_rows
