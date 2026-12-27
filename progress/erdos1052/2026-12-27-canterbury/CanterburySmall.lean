import CanterburyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n e a b c d p v K L A : ℕ} {S : Finset ℕ}

-- For the few small primes, group v into blocks of length L.
theorem ctb_local (lp : 1 ≤ L) (pp : 2 ≤ p) (v : ℕ) :
    (v+1)^L ≤ (if p ∈ range (2^L) then L^L else 1)*p^v := by
  simp only [mem_range]
  split
  · have cover : v+1 ≤ L*(v/L+1) := by
      have := Nat.div_add_mod v L
      have := Nat.mod_lt v lp
      rw [mul_add, mul_one]
      omega
    have bound : v+1 ≤ L*2^(v/L) :=
      cover.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
    apply (Nat.pow_le_pow_left bound L).trans
    rw [mul_pow, ←pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.div_mul_le_self v L)).trans (Nat.pow_le_pow_left pp v))
  next large =>
    rw [one_mul]
    have bound : v+1 ≤ 2^v := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left bound L).trans
    rw [←pow_mul, mul_comm v L, pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt large) v

theorem ctb_small (lp : 1 ≤ L) (cp : 0 < c) :
    c.divisors.card^L ≤ L^(L*2^L)*c := by
  have bound := ctb_collect (L:=L) (B:=L^L) cp (one_le_pow₀ lp) (range (2^L))
    (fun _ m => ctb_local lp (Nat.prime_of_mem_primeFactors m).two_le _)
  rw [card_range, ←pow_mul] at bound
  exact bound

#print axioms ctb_local
#print axioms ctb_small

end FiveSeedForest
