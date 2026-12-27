import CannaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b c d p v K L A : ℕ} {S : Finset ℕ}

theorem ctb_extend {T : Finset ℕ} (ap : 0 < a) (sub : a.primeFactors ⊆ T) :
    a.divisors.card = ∏ p ∈ T, (a.factorization p + 1) := by
  rw [Nat.card_divisors ap.ne']
  apply prod_subset sub
  intro p _ out
  have zero : a.factorization p = 0 := by
    by_contra h
    exact out (by simpa only [←Nat.support_factorization, Finsupp.mem_support_iff] using h)
  rw [zero, zero_add]

-- Extending both products to the same primes works even when a and b
-- have common factors.
theorem ctb_submul (ap : 0 < a) (bp : 0 < b) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  have nz := (Nat.mul_pos ap bp).ne'
  have left := Nat.primeFactors_mono (dvd_mul_right a b) nz
  have right := Nat.primeFactors_mono (dvd_mul_left b a) nz
  rw [Nat.card_divisors nz, ctb_extend ap left, ctb_extend bp right, ←prod_mul_distrib]
  apply prod_le_prod'
  intro p _
  rw [Nat.factorization_mul ap.ne' bp.ne', Finsupp.add_apply]
  nlinarith

theorem ctb_collect {B : ℕ} (cp : 0 < c) (bp : 1 ≤ B) (T : Finset ℕ)
    (localBound : ∀ p ∈ c.primeFactors,
      (c.factorization p+1)^L ≤ (if p ∈ T then B else 1)*p^c.factorization p) :
    c.divisors.card^L ≤ B^T.card*c := by
  let U := c.primeFactors.filter fun p => p ∈ T
  have sub : U ⊆ T := fun _ m => (mem_filter.mp m).2
  rw [Nat.card_divisors cp.ne', ←prod_pow]
  calc
    _ ≤ ∏ p ∈ c.primeFactors, ((if p ∈ T then B else 1)*p^c.factorization p) :=
      prod_le_prod' localBound
    _ = B^U.card*c := by
      rw [prod_mul_distrib, ←prod_filter, prod_const,
        ←Nat.prod_primeFactors_pow_factorization cp.ne']
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right bp (card_le_card sub))

#print axioms ctb_extend
#print axioms ctb_submul
#print axioms ctb_collect

end FiveSeedForest
