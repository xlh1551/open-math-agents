import FiveSuccessorBranches
import FiveSuccessorFamilyBridge
import FiveSuccessorScanAll
import FiveSuccessorNumbers
import FiveExactFamilyBudget
namespace FiveSuccessorPool
open FiveNoFive FivePairPowers Finset
set_option autoImplicit false

theorem every_prime_family {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (n7 : p≠7) : 2≤(orderFamily n S p).card :=
  all_families_from D big h13 pp pa n7 passpoolTree (fun _ => only_one_seven)

theorem exact_family_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) :
    let a := padicValNat 2 n
    (highOrderIndices a).card+(a.primeFactors.erase 7).card+(powerPairs a).card+
      (∑z∈S,(aboveBillion n S z).card)≤(large (ordinary n S) billionThreshold).card :=
  FiveExactFamilyBudget.universal_root_budget D big h13 (fun _ => every_prime_family D big h13)

theorem weighted_budget {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n)
    (h13 : 13∣n) :
    let a := padicValNat 2 n
    (highOrderIndices a).card+(a.primeFactors.erase 7).card+pairWeight a+4≤
      (large (ordinary n S) billionThreshold).card := by
  have count := FiveUniversalFamilyBudget.all_power_count_of_families D big h13
    (fun _ => every_prime_family D big h13)
  have w := weight_le_card (a:=padicValNat 2 n) (by omega)
  dsimp only at count ⊢
  omega
theorem prime_block_successor_count {n p : ℕ} {S : Finset ℕ} (D : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (pp : p.Prime) (pa : p∣padicValNat 2 n)
    (high : 32≤p) (rp : (FermatSquarefree.block p).Prime) :
    (((p-2)/5).primeFactors.erase 7).card+1≤(orderFamily n S p).card :=
  prime_block_branch_count D big h13 pp pa high rp passpoolTree (fun _ => only_one_seven)
end FiveSuccessorPool
#print axioms FiveSuccessorPool.every_prime_family
#print axioms FiveSuccessorPool.exact_family_budget
#print axioms FiveSuccessorPool.weighted_budget
#print axioms FiveSuccessorPool.prime_block_successor_count
