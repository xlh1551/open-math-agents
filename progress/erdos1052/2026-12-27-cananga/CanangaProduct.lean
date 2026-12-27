import CanangaOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

theorem cng_product {b E j : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) (div : j ∣ E) :
    (∏ i ∈ j.divisors, cngBlock b E i) = 2^(b*j)+1 := by
  have pair : Set.PairwiseDisjoint (↑j.divisors) (cngPool b E) := by
    intro i _ k _ ne
    exact cng_disjoint ne
  unfold cngBlock
  rw [←prod_biUnion pair, cng_union odd div]
  exact Nat.prod_primeFactors_of_squarefree
    (sq.squarefree_of_dvd (aty_lift odd (Nat.mul_dvd_mul_left b div)))

theorem cng_first {b E : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) : cngBlock b E 1 = 2^b+1 := by
  simpa only [Nat.divisors_one, prod_singleton, mul_one] using
    cng_product odd sq (one_dvd E)

theorem cng_split {b E : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) :
    arnU b * (∏ i ∈ E.divisors.erase 1, cngBlock b E i) = arnU (b*E) := by
  have ne : E ≠ 0 := by
    have := Nat.odd_iff.mp (odd.of_dvd_nat (dvd_mul_left E b))
    omega
  have eq := cng_product odd sq (dvd_refl E)
  rw [←mul_prod_erase _ _ (Nat.one_mem_divisors.mpr ne), cng_first odd sq,
    arn_identity (odd.of_dvd_nat (dvd_mul_right b E)), arn_identity odd, mul_assoc] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq

theorem cng_dvd {b E : ℕ} (odd : Odd (b*E))
    (sq : Squarefree (2^(b*E)+1)) :
    (∏ i ∈ E.divisors.erase 1, cngBlock b E i) ∣ arnU (b*E) := by
  rw [←cng_split odd sq]
  exact dvd_mul_left _ _

#print axioms cng_product
#print axioms cng_first
#print axioms cng_split
#print axioms cng_dvd

end FiveSeedForest
