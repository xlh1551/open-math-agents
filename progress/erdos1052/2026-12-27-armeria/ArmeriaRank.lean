import ArmeriaPeak

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {a b P : ℕ}

-- A proper divisor removes a non-3 prime from the support of an odd seed.
-- Squarefreeness suffices because the two support products are unequal.
theorem arm_rank (odd : Odd a) (sq : Squarefree (2^a+1 : ℕ)) (dv : b∣a) (lt : b<a) :
    ((2^b+1 : ℕ).primeFactors.erase 3).card+1≤((2^a+1 : ℕ).primeFactors.erase 3).card := by
  have div := aty_lift odd dv
  have sub := Nat.primeFactors_mono div (Nat.succ_ne_zero _)
  have ob := odd.of_dvd_nat dv
  have three : 3∣2^b+1 := by simpa only [one_pow] using ob.nat_add_dvd_pow_add_pow 2 1
  have mb := Nat.prime_three.mem_primeFactors three (Nat.succ_ne_zero _)
  have ma := sub mb
  have neq : (2^b+1 : ℕ).primeFactors ≠ (2^a+1 : ℕ).primeFactors := by
    intro eq
    have bad := congrArg (fun T : Finset ℕ => ∏ p∈T,p) eq
    simp only [Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd div),
      Nat.prod_primeFactors_of_squarefree sq] at bad
    have := Nat.pow_lt_pow_right (by decide : 1<2) lt
    omega
  have strict : (2^b+1 : ℕ).primeFactors ⊂ (2^a+1 : ℕ).primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩
  have h := card_lt_card strict
  have rb := card_erase_add_one mb
  have ra := card_erase_add_one ma
  omega

theorem arm_power (pos : 0<P) (odd : Odd a) (sq : Squarefree (2^a+1 : ℕ))
    (high : ∀ p : ℕ,p.Prime → p∣a → p≤P) :
    a≤P^((2^a+1 : ℕ).primeFactors.erase 3).card := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases one : a=1
    · exact one.le.trans (Nat.one_le_pow _ _ pos)
    have pp := Nat.minFac_prime one
    have upper := high _ pp (Nat.minFac_dvd a)
    obtain ⟨b,eq⟩ := Nat.minFac_dvd a
    have dv : b∣a := by rw [eq];exact dvd_mul_left _ _
    have ob := odd.of_dvd_nat dv
    have bp : 0<b := by have := Nat.odd_iff.mp ob;omega
    have small : b<a := calc
      b = 1*b := (one_mul b).symm
      _ < a.minFac*b := Nat.mul_lt_mul_of_pos_right pp.one_lt bp
      _ = a := eq.symm
    have lower := ih b small ob (sq.squarefree_of_dvd (aty_lift odd dv))
      (fun p hp d => high p hp (d.trans dv))
    calc
      a = a.minFac*b := eq
      _ ≤ P*P^((2^b+1 : ℕ).primeFactors.erase 3).card := Nat.mul_le_mul upper lower
      _ = P^(((2^b+1 : ℕ).primeFactors.erase 3).card+1) := by rw [pow_succ']
      _ ≤ P^((2^a+1 : ℕ).primeFactors.erase 3).card :=
        Nat.pow_le_pow_right pos (arm_rank odd sq dv small)

#print axioms arm_rank
#print axioms arm_power

end FiveSeedForest
