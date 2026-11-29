import FiveParentActual
import FivePacking53LowBound
namespace FiveBinaryPacking
open FiveParentCatalog FiveNoFive FiveBothOrders Finset
theorem low_thirteen {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) : (smallBinary b).card≤13 := by
  apply bound53Low D (smallBinary b)
  · intro q qm
    exact (Nat.dvd_of_mem_primeFactors (mem_filter.mp qm).1).trans (binary_lift D ba)
  · intro q qm
    obtain ⟨m,c⟩ := mem_filter.mp qm
    obtain ⟨qp,hit,_⟩ := Nat.mem_primeFactors.mp m
    obtain ⟨d,m,_⟩ := (low_exact D big h13 low ba qp c).mp hit
    exact ⟨d,m⟩
end FiveBinaryPacking
#print axioms FiveBinaryPacking.low_thirteen
