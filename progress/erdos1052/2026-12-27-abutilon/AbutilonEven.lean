import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_high (op : Odd p) (tt : t+1=2*k) (dd : D=2^k) (mm : M=2^t)
    (hh : H=2^((u+1)/2)) (eq8 : q ≡ 1+2^u [MOD 8])
    (eq : M*q+D*H+p*b=M*(1+2^u)+2^u+p*a) (pv : 2^v∣m+t)
    (high : 2*k+3+2*v≤u) (hc : c=2*k+2+v) :
    (2:ℤ)^c∣((m*D^2*2^u:ℕ):ℤ) ∧ (2:ℤ)^c∣((m*D^2*H:ℕ):ℤ) ∧
      (2:ℤ)^c∣abtL m t D (2^u) H a b := by
  have db : 2^c∣2^u := pow_dvd_pow 2 (show c≤u by omega)
  have dh : 2^c∣D*H := by
    rw [dd,hh,←pow_add]
    exact pow_dvd_pow 2 (show c≤k+(u+1)/2 by omega)
  have cut : 2^(2*k+2)∣2^c := pow_dvd_pow 2 (show 2*k+2≤c by omega)
  have modulus : M*8=2^(2*k+2) := by
    rw [mm,show (8:ℕ)=2^3 by decide,←pow_add,show t+3=2*k+2 by omega]
  have qmod := eq8.mul_left' M
  rw [modulus] at qmod
  have part := qmod.add ((cut.trans dh).modEq_zero_nat.trans (cut.trans db).zero_modEq_nat)
  have full : M*q+D*H+p*b ≡ M*(1+2^u)+2^u+p*a [MOD 2^(2*k+2)] := by rw [eq]
  have same := Nat.ModEq.cancel_left_of_coprime
    ((Nat.coprime_two_left.mpr op).pow_left (2*k+2)) (part.add_left_cancel full)
  have dz : (2:ℤ)^(2*k+2)∣(a:ℤ)-b := by simpa using same.dvd
  have cast (S : ℕ) (dv : 2^c∣S) : (2:ℤ)^c∣(S:ℤ) := by exact_mod_cast dv
  have jw : 2^c∣m*D^2*H := by
    rw [show m*D^2*H=(m*D)*(D*H) by ring]
    exact dvd_mul_of_dvd_right dh _
  refine ⟨cast _ (dvd_mul_of_dvd_right db _),cast _ jw,?_⟩
  have term : (2:ℤ)^c∣((m+t:ℕ):ℤ)*((a:ℤ)-b) := by
    rw [show c=v+(2*k+2) by omega,pow_add]
    exact mul_dvd_mul (by exact_mod_cast pv) dz
  have splitL : abtL m t D (2^u) H a b =
      (((m*2^u:ℕ):ℤ)-((m*D*H:ℕ):ℤ))+((m+t:ℕ):ℤ)*((a:ℤ)-b) := by
    unfold abtL
    push_cast
    ring
  rw [splitL]
  apply dvd_add _ term
  refine dvd_sub (cast _ (dvd_mul_of_dvd_right db m)) (cast _ ?_)
  rw [mul_assoc]
  exact dvd_mul_of_dvd_right dh m

#print axioms abt_high

end FiveSeedForest
