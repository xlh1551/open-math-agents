import FivePackingLowResult
import FiveBinaryDivisorGrowth
namespace FiveBinaryPacking
open Finset FivePairPowers FiveParentCatalog FiveNoFive

theorem large_from_cap {n b k : ℕ} {S : Finset ℕ} (D : Data n S)
    (ba : b∣padicValNat 2 n) (cap : (smallBinary b).card≤k) :
    b.divisors.card+pairWeight b≤k+((2^b+1).primeFactors.filter (1000000000<·)).card := by
  have h := FiveBinaryDivisorGrowth.divisor_growth D ba
  have split := Finset.card_filter_add_card_filter_not (s:=(2^b+1).primeFactors) (fun q => q≤1000000000)
  simp only [Nat.not_le] at split
  change ((2^b+1).primeFactors.filter (·≤1000000000)).card≤k at cap
  omega

theorem low_large_count {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (low : n.factorization 11=2)
    (ba : b∣padicValNat 2 n) : b.divisors.card+pairWeight b≤
      13+((2^b+1).primeFactors.filter (1000000000<·)).card :=
  large_from_cap D ba (low_thirteen D big h13 low ba)
end FiveBinaryPacking
#print axioms FiveBinaryPacking.low_large_count
