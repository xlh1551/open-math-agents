import FiveBothDivisorMass
import FiveBothCubicGrowth
namespace FiveBothOrders
open FiveNoFive Finset
theorem small_cubic {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    (∏q∈(2^b+1).primeFactors.filter (·≤1000000000),q)^2≤54*b^3 :=
  small_cubic_of_rows D ba (rows_for_divisor D (rows D big h13) exact_orders ba)
theorem large_cubic {n b B : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    let L := (2^b+1).primeFactors.filter (fun q => 1000000000<q)
    (∀q∈L,q≤B) → (2^b+1)^2 ≤ 54*b^3*(B^L.card)^2 :=
  large_cubic_of_rows D ba (rows_for_divisor D (rows D big h13) exact_orders ba)
end FiveBothOrders
#print axioms FiveBothOrders.small_cubic
#print axioms FiveBothOrders.large_cubic
