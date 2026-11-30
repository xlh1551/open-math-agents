import FiveBinaryFold160627Complete
import FiveBinaryDirectExceptions

namespace FivePrimeComplements
open FiveNoFive FiveBothOrders FermatSquarefree Finset
set_option autoImplicit false

def sevenExceptions : List ℕ := [746743,2550853,3730777,8265199,59494867,103443787,166626487]

/-- If a composite block above index seven contains at most one large prime,
its index belongs to this explicit list of seven candidates. -/
theorem seven_of_one_large {n p : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n) (hi : 7<p) (comp : ¬(block p).Prime)
    (few : (large (block p).primeFactors billionThreshold).card≤1) : p∈sevenExceptions := by
  by_cases old : p∈leftover
  · change p∈160627::sevenExceptions at old
    rcases List.mem_cons.mp old with rfl|h
    · have many:=FiveBinaryFold160627.two_large D big h13 pa
      omega
    · exact h
  · have many:=direct_of_composite_outside D big h13 pp pa hi comp old
    omega
end FivePrimeComplements
#print axioms FivePrimeComplements.seven_of_one_large
