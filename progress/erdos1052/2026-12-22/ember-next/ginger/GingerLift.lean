import GingerValue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def gingerLift (u q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := gingerLift u q i
    if (2^u*r^2+1)%2^(i+1)=r*q%2^(i+1) then r else r+2^i

theorem ginger_next (d i : ℕ) :
    d%2^(i+1)=d%2^i ∨ d%2^(i+1)=d%2^i+2^i := by
  let b := 2^i
  have pos : 0<b := by unfold b;positivity
  have lt : d%2^(i+1)<2*b := by
    rw [pow_succ'];exact Nat.mod_lt _ (by positivity)
  have hit : d%2^(i+1)%b=d%b := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : i≤ i+1))
  change d%2^(i+1)=d%b ∨ d%2^(i+1)=d%b+b
  by_cases h : d%2^(i+1)<b
  · left
    rwa [Nat.mod_eq_of_lt h] at hit
  right
  rw [Nat.mod_eq_sub_mod (by omega : b≤d%2^(i+1)),
    Nat.mod_eq_of_lt (by omega : d%2^(i+1)-b<b)] at hit
  omega

theorem ginger_lift (main : 2^u*d^2+1 ≡ d*q [MOD 2^j]) (pos : 0<u)
    (odd : Odd q) (le : i≤j) : gingerLift u q i=d%2^i := by
  induction i with
  | zero => rw [gingerLift,pow_zero,Nat.mod_one]
  | succ i ih =>
    have prev := ih (by omega)
    let r := gingerLift u q i
    have low : d ≡ r [MOD 2^i] := by
      unfold r Nat.ModEq
      rw [prev,Nat.mod_mod]
    have up := ((low.pow 2).mul_left' (2^u)).add_right 1
    rw [←pow_add] at up
    have step := main.of_dvd (pow_dvd_pow 2 le)
    have mid := up.of_dvd (pow_dvd_pow 2 (by omega : i+1≤u+i))
    rw [gingerLift]
    split
    · next hit =>
        have valid : 2^u*r^2+1 ≡ r*q [MOD 2^(i+1)] := hit
        have eq := Nat.ModEq.cancel_right_of_coprime
          ((Nat.coprime_two_right.mpr odd).pow_right (i+1)).symm
          ((step.symm.trans mid).trans valid)
        have cap : r<2^(i+1) := by
          unfold r
          rw [prev]
          exact (Nat.mod_lt d (by positivity : 0<2^i)).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega : i≤ i+1))
        exact ((show d%2^(i+1)=r%2^(i+1) from eq).trans (Nat.mod_eq_of_lt cap)).symm
    · next miss =>
        rcases ginger_next d i with same|large
        · have eq : d ≡ r [MOD 2^(i+1)] := by
            unfold Nat.ModEq r
            rw [prev,←same,Nat.mod_mod]
          exact (miss ((mid.symm.trans step).trans (eq.mul_right q))).elim
        rw [prev,large]

#print axioms ginger_next
#print axioms ginger_lift

end FiveSeedForest
