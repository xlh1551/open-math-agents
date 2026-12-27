import BartoniaFactor

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b : ℕ} {S : Finset ℕ}

theorem bto_lift (odd : Odd b) (div : a∣b) : 2^(5*a)+1∣2^(5*b)+1 :=
  aty_lift ((by decide : Odd (5:ℕ)).mul odd) (Nat.mul_dvd_mul_left 5 div)

theorem bto_common {g : ℕ} (odd : Odd b) (div : a∣b) (no : ¬5∣b)
    (first : g∣2^(5*a)+1) (second : g∣2^b+1) : g∣2^a+1 := by
  have oa := odd.of_dvd_nat div
  have both := Nat.dvd_gcd (index_order ((by decide : Odd (5:ℕ)).mul oa) first)
    (index_order odd second)
  obtain ⟨k,hk⟩ := div
  have miss : ¬5∣k := fun h => no (by rw [hk];exact dvd_mul_of_dvd_right h _)
  have gcd : Nat.gcd 5 k=1 := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr miss
  rw [hk,Nat.mul_comm a k,Nat.gcd_mul_right,gcd,one_mul] at both
  have power := orderOf_dvd_iff_pow_eq_one.mp both
  rw [oa.neg_pow] at power
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -power

theorem bto_div (D : Data n S) (seed : ArnSeed n S b) (sq : Squarefree (2^(5*b)+1))
    (no : ¬5∣b) (div : a∣b) : btoH a∣btoH b := by
  have lift := bto_lift seed.odd div
  have form := bto_form D (arn_restrict seed div)
  have small := sq.squarefree_of_dvd lift
  rw [form] at small
  have cop := Nat.coprime_of_squarefree_mul small
  have clean : Nat.Coprime (11*btoH a) (2^b+1) := by
    let g := Nat.gcd (11*btoH a) (2^b+1)
    have left : g∣11*btoH a := Nat.gcd_dvd_left _ _
    have right : g∣2^b+1 := Nat.gcd_dvd_right _ _
    have first : g∣2^(5*a)+1 := by rw [form];exact dvd_mul_of_dvd_right left _
    have hit := bto_common seed.odd div no first right
    have one := Nat.dvd_gcd hit left
    rw [cop.gcd_eq_one] at one
    exact Nat.dvd_one.mp one
  have hit : 11*btoH a∣2^(5*b)+1 := by
    apply dvd_trans _ lift
    rw [form]
    exact dvd_mul_left _ _
  rw [bto_form D seed] at hit
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<11) (clean.dvd_of_dvd_mul_left hit)

#print axioms bto_lift
#print axioms bto_common
#print axioms bto_div

end FiveSeedForest
