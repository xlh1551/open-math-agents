import AconiteBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem borage_coprime (even : D%2=0) (m : ℕ) : Nat.Coprime (2^m) (D+1) :=
  ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : (D+1)%2=1))).pow_right _).symm

theorem borage_divisor (H : Aconite D Y p w u v t n z) : 2^min u v ∣ D := by
  have dl := pow_dvd_pow 2 (min_le_left u v)
  have dr := pow_dvd_pow 2 (min_le_right u v)
  have dv := dvd_mul_of_dvd_left dr t
  have eq := H.root.of_dvd (pow_dvd_pow 2 ((min_le_left u v).trans H.le))
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.cancel_left_of_coprime (borage_coprime H.even _)
  rw [mul_zero]
  apply Nat.ModEq.add_right_cancel dl.modEq_zero_nat
  rw [add_zero]
  exact eq.trans (dvd_mul_of_dvd_right dv (D+1)).modEq_zero_nat

theorem borage_expand (H : Aconite D Y p w u v t n z)
    (rw' : r≤w) (rr : r≤u+2*min u v) :
    D+2^u+(2^u)^2 ≡ 2^v*t+2^u*2^v*t [MOD 2^r] := by
  let B := 2^u
  let d := D+1
  have dd := borage_divisor H
  have db := pow_dvd_pow 2 (min_le_left u v)
  have span : 2^r∣B*(2^min u v)^2 := by
    unfold B
    rw [←pow_mul,←pow_add]
    exact pow_dvd_pow 2 (by omega)
  have z1 : 2^r∣B*D^2 := span.trans (Nat.mul_dvd_mul_left B (pow_dvd_pow_of_dvd dd 2))
  have z2 : 2^r∣B^2*D := by
    rw [sq,mul_assoc]
    apply span.trans
    rw [sq]
    exact Nat.mul_dvd_mul_left B (Nat.mul_dvd_mul db dd)
  have root : d*D+B ≡ d*(2^v*t) [MOD 2^r] := H.root.of_dvd (pow_dvd_pow 2 rw')
  apply Nat.ModEq.cancel_left_of_coprime (borage_coprime H.even r)
  apply Nat.ModEq.add_right_cancel z1.modEq_zero_nat
  calc
    _ = (d*D+B)*(1+B)+B^2*D := by unfold d B;ring
    _ ≡ d*(2^v*t)*(1+B)+0 [MOD 2^r] := (root.mul_right _).add z2.modEq_zero_nat
    _ = _ := by unfold d B;ring

#print axioms borage_coprime
#print axioms borage_divisor
#print axioms borage_expand

end FiveSeedForest
