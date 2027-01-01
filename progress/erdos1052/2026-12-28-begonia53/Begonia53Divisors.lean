import Begonia53Powers

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000

variable {n u : ℕ} {S : Finset ℕ}

/-- A prime with multiplicity e contributes e+1 divisors, at most 2^e. -/
theorem bgn_divisors (nz : u ≠ 0) : u.divisors.card ≤ 2^bgnMass u := by
  rw [Nat.card_divisors nz,bgnMass,←prod_pow_eq_pow_sum]
  exact prod_le_prod' fun _ _ => Nat.lt_two_pow_self

#print axioms bgn_divisors

/-- For a given total multiplicity the largest sum of powers of two
occurs when all of it lies at one base. -/
theorem bgn_total (T : Finset ℕ) (g : ℕ → ℕ) :
    (∑ s ∈ T, (2:ℕ)^g s) + 1 ≤ T.card + 2^(∑ s ∈ T, g s) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert s T sm ih =>
    rw [sum_insert sm,card_insert_of_notMem sm,sum_insert sm,pow_add]
    have add (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : a+b ≤ a*b+1 := by
      have aux := Nat.mul_le_mul_left (a-1) hb
      rw [mul_one,Nat.sub_mul,one_mul] at aux
      have le := Nat.mul_le_mul_right b ha
      rw [one_mul] at le
      omega
    have step := add (2^g s) (2^(∑ t ∈ T, g t))
      (show 0 < (2:ℕ)^g s by positivity) (show 0 < (2:ℕ)^(∑ t ∈ T, g t) by positivity)
    omega

#print axioms bgn_total

theorem bgn_bound (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (few : (antOther n S).card ≤ 4) :
    (acnPairs n S).card ≤ 4 + 2^(antOther n S).card := by
  let g := fun s => bgnMass (bgnOdd n s)
  have sum : (acnPairs n S).card ≤ ∑ s ∈ S, (2:ℕ)^g s := by
    rw [ant_card D]
    exact sum_le_sum fun s sm => bgn_divisors (bgn_nonzero D sm)
  have mass : (∑ s ∈ S, g s) ≤ (antOther n S).card := bgn_mass D large cost at60 few
  have power := Nat.pow_le_pow_right Nat.zero_lt_two mass
  have total := bgn_total S g
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  omega

#print axioms bgn_bound

end FiveSeedForest
