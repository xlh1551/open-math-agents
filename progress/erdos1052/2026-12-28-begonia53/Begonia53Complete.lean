import Begonia53Divisors

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n : ℕ} {S : Finset ℕ}

/-- The odd parts have at most four prime factors in total, counted
with multiplicity, as soon as the divisor sum reaches twelve. -/
theorem bgn_twelve (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 12 ≤ (acnPairs n S).card) :
    (∑ s ∈ S, bgnMass (bgnOdd n s)) ≤ (antOther n S).card ∧
      (acnPairs n S).card + (antOther n S).card ≤ 16 := by
  have count := (asr_count D large cost at60 many).1
  exact ⟨bgn_mass D large cost at60 (by omega),count⟩

#print axioms bgn_twelve

/-- At thirteen indices at most three prime-power indices are
available. They can account for only four plus eight divisors. -/
theorem bgn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    (∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) ≤ 12 := by
  rw [←ant_card D]
  by_contra! many
  have count := (asr_count D large cost at60 many.le).1
  have few : (antOther n S).card ≤ 3 := by omega
  have bound := bgn_bound D large cost at60 (by omega)
  have cap := Nat.pow_le_pow_right Nat.zero_lt_two few
  omega

#print axioms bgn_complete

theorem bgn_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (many : 12 < ∑ s ∈ S, ((n.factorization s).divMaxPow 2).divisors.card) :
    61 ≤ kdnM n S := by
  have ne : kdnM n S ≠ 60 := fun at60 => many.not_ge (bgn_complete D large cost at60)
  exact Nat.lt_of_le_of_ne (thl_complete D large cost) (Ne.symm ne)

#print axioms bgn_raise

end FiveSeedForest
