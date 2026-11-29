import FiveBinaryPackingGrowth
import FivePackingUniversal
namespace FiveBinaryPacking
open FivePairPowers FiveNoFive
theorem large_count {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ba : b∣padicValNat 2 n) :
    b.divisors.card+pairWeight b≤23+((2^b+1).primeFactors.filter (1000000000<·)).card :=
  large_from_cap D ba (twenty_three D big h13 ba)
end FiveBinaryPacking
#print axioms FiveBinaryPacking.large_count
