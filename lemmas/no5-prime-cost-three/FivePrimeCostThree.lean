import FiveDoublePrime31
import FiveRequired31Finalists
import FivePrice361Impossible
import FivePrice901Impossible
import FivePrice1501Impossible
import FivePrimeEnhancedBudget

namespace FiveSeedForest
open FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

/-- Each prime-index component other than the exceptional index 7
uses at least three odd payments. -/
theorem prime_cost_at_least_three {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (ids : d ∣ padicValNat 2 n)
    (prime : d.Prime) (other : d ≠ 7) :
    3 ≤ oddCost S (blockForest n S d) := by
  by_contra! high
  have cheap : oddCost S (blockForest n S d) ≤ 2 := by omega
  have notOne := mt (single_cost_exact_index F big h13 ids prime.one_lt).mp other
  have two : oddCost S (blockForest n S d) = 2 := by omega
  have owns := prime_cost_two_owns_31 F big h13 ids prime other cheap
  have large : 64 ≤ d := by
    by_contra! small
    exact other (no_index_below_1777 F ids prime dvd_rfl (by omega))
  rcases Required31Table.two_cost_price_finalists F big h13 ids prime other two owns with
    p361 | p901 | p1501
  · exact price361_impossible F big h13 ids prime other cheap owns p361
  · exact price901_impossible F big h13 ids prime large cheap p901 owns
  · exact price1501_impossible F big h13 ids prime other cheap owns p1501

/-- Distinct prime divisors strengthen the total multiplicity lower bound. -/
theorem prime_cost_budget {n : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) :
    2 * ((padicValNat 2 n).divisors.card - 1) + (padicValNat 2 n).primeFactors.card ≤
      (if 7 ∣ padicValNat 2 n then 2 else 0) + ∑ s ∈ S, n.factorization s :=
  prime_enhanced_budget F big h13
    (fun d prime ids other => prime_cost_at_least_three F big h13 ids prime other)

end FiveSeedForest

#print axioms FiveSeedForest.prime_cost_at_least_three
#print axioms FiveSeedForest.prime_cost_budget
