import Acanthus53Count

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 20000

variable {n s : ℕ} {S : Finset ℕ}

/-- An unconditional comparison on the large 53 branch, before selecting
the binary cost or the index. -/
theorem acn_divisors (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤
      ((crdOutside n S \ S).filter (yrrRoot n S)).card := by
  apply le_trans _ (acn_count D large shape)
  rw [acnPairs, card_sigma]
  apply le_of_eq
  exact sum_congr rfl fun s sm => (acn_card (acn_base D sm).2).symm

/-- A lower approximation to 1024 times the binary logarithm, certified
by exact powers on the five repeated bases. -/
def acnWeight (s : ℕ) : ℕ :=
  if s = 11 then 3542 else if s = 17 then 4185 else if s = 19 then 4349
  else if s = 53 then 5865 else 6455

theorem acn_weight (m : s ∈ crlLabels 53) : 2^acnWeight s ≤ s^1024 := by
  simp only [crlLabels, mem_insert, mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem acn_weighted {C : ℕ} (shape : S = crlLabels 53)
    (cap : (∏ s ∈ S, (crdPower n s+1)) ≤ 2^C) :
    (∑ s ∈ S, acnWeight s * n.factorization s) ≤ C*1024 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (∏ s ∈ S, (crdPower n s+1))^1024 := by
      rw [←prod_pow_eq_pow_sum, ←prod_pow]
      apply prod_le_prod'
      intro s sm
      rw [pow_mul]
      apply le_trans (Nat.pow_le_pow_left (acn_weight (shape ▸ sm)) (n.factorization s))
      rw [←pow_mul, Nat.mul_comm 1024, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (2^C)^1024 := Nat.pow_le_pow_left cap _
    _ = _ := (pow_mul 2 C 1024).symm

theorem acn_height (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, acnWeight s * n.factorization s) ≤ 511705088*1024 :=
  acn_weighted (scl_equality D large cost).1 (zzp_complete D large cost at60)

/-- The sum of the divisor counts of the odd parts of the five exponents
is bounded by the available ordinary outside roots. -/
theorem acn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 22 :=
  (acn_divisors D large (scl_equality D large cost).1).trans (abl_complete D large cost at60)

theorem acn_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 22 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (acn_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms acn_divisors
#print axioms acn_weight
#print axioms acn_weighted
#print axioms acn_height
#print axioms acn_complete
#print axioms acn_raise

end FiveSeedForest
