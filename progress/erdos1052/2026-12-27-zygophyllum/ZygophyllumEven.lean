import ZygophyllumNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem zph_high (op : Odd p) (om : Odd m) (high : 9≤u) (hh : H=2^((u+1)/2))
    (eq8 : q ≡ 1+2^u [MOD 8]) (eq : 2*q+2*H+p*b=2*(1+2^u)+2^u+p*a)
    (hc : c=5 ∨ c=6 ∧ 4∣m+1) :
    (2:ℤ)^c∣((4*m*2^u:ℕ):ℤ) ∧ (2:ℤ)^c∣((4*m*H:ℕ):ℤ) ∧
      (2:ℤ)^c∣zphL m (2^u) H a b := by
  have db : 64∣2^u := pow_dvd_pow 2 (show 6≤u by omega)
  have dh : 32∣H := by
    rw [hh]
    exact pow_dvd_pow 2 (show 5≤(u+1)/2 by omega)
  have dh2 : 64∣2*H := mul_dvd_mul_left 2 dh
  have d16 : 16∣64 := by decide
  have part := (eq8.mul_left' 2).add
    ((d16.trans dh2).modEq_zero_nat.trans (d16.trans db).zero_modEq_nat)
  have full : 2*q+2*H+p*b ≡ 2*(1+2^u)+2^u+p*a [MOD 16] := by rw [eq]
  have same := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr op).pow_left 4)
    (part.add_left_cancel full)
  have dz : (16:ℤ)∣(a:ℤ)-b := same.dvd
  have dm : 64∣2*m*H := by
    rw [mul_comm 2 m,mul_assoc]
    exact dvd_mul_of_dvd_right dh2 m
  have j64 : (64:ℤ)∣((4*m*2^u:ℕ):ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right db _)
  have w64 : (64:ℤ)∣((4*m*H:ℕ):ℤ) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [show 4*m*H=2*(2*m*H) by ring]
    exact dvd_mul_of_dvd_right dm 2
  have base64 : (64:ℤ)∣((m*2^u:ℕ):ℤ)-((2*m*H:ℕ):ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right db m))
      (Int.natCast_dvd_natCast.mpr dm)
  have splitL : zphL m (2^u) H a b =
      (((m*2^u:ℕ):ℤ)-((2*m*H:ℕ):ℤ))+((m+1:ℕ):ℤ)*((a:ℤ)-b) := by
    unfold zphL
    push_cast
    ring
  rw [splitL]
  rcases hc with rfl|⟨rfl,four⟩
  · have parity := Nat.odd_iff.mp om
    have even : (2:ℤ)∣((m+1:ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (show 2∣m+1 by omega)
    have cut : (32:ℤ)∣64 := by decide
    exact ⟨cut.trans j64,cut.trans w64,dvd_add (cut.trans base64) (mul_dvd_mul even dz)⟩
  exact ⟨j64,w64,dvd_add base64 (mul_dvd_mul (Int.natCast_dvd_natCast.mpr four) dz)⟩

#print axioms zph_high

end FiveSeedForest
