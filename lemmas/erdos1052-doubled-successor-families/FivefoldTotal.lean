import FivefoldWeightedBudget
import FivefoldCompleteFamily
namespace FivefoldPool
open FiveNoFive FiveSuccessorPool Finset
theorem total_cost {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) (h13 : 13∣n) :
    (∑d∈highOrderIndices (padicValNat 2 n),familyCost (padicValNat 2 n) d) +
    (∑z∈S,(aboveBillion n S z).card)≤(large (ordinary n S) billionThreshold).card :=
  total_cost_from D big h13 (fun _ => doubled_successor_family D big h13)
end FivefoldPool
#print axioms FivefoldPool.total_cost
